"""Exact divisor sums sigma(X) for up to 128 integers below 2^62.

Pipeline per number: trial division by the primes up to 47 (gated by one
primorial gcd), an exact perfect-square shortcut, a Baillie-PSW primality
test (deterministic below 2^64: strong Miller-Rabin base 2 plus a strong
Lucas test with Selfridge parameters), then for hard composites a few
Fermat steps, Pollard p-1 stages (bounds 1000, 6000, 12000, using the
C-implemented built-in pow) interleaved with Pollard-Brent rho, which
resumes where it left off between p-1 stages and restarts with a new
polynomial constant if a cycle closes without a factor.
"""

import base64
import math
import os
import sys

# Pollard p-1 stage exponents, base85-encoded big-endian integers.
# Stage 1 is lcm(1..1000); stages 2 and 3 are the ratios that raise the
# bound to lcm(1..6000) and lcm(1..12000). Decoded lazily, only when a
# hard composite actually reaches that stage.
_STAGE_B85 = (
    "JN*I4oih2qEp&LHH>)|s<#6d>3>r9LL(g08Q9_ajek`LvsUk8$JX?DXBqy^`Y62Syw4fK^=OqTfe;of|T?|Ob-drW~hRfmNfjuGW{-04UyO??lYcst2d=9j8uheYo?TA?~LAPs$A<D}?86ICuIH`2|ksWy*X$$YkKaTo)`~T(e8ZGrY?YG3?UW((~)G5*~vvrYrU*bYUKwAn?O%0`%Ckm;K$Y6!&l)-uc",
    "0xL`Dh0Tdnu_ee4*3HEnp=HeW3MQ^+;x;_+vt^Xl7y<FOjd6m`t~3Cjwt1n)^G=Vw3|DfJTf(PcoNnaod*D~`CL(A#)o~kfeKB}rSa>}N>N)Fs2i5a~dc>!G+0r5>io2bT!FS?X3SD?-HjVlGj4~v2*D_pN)L$Sl6tr)IPBHGBu(H0eIYlT6Gx{p{*sDY;Or{Mo3eA0hZa*V<kCdmsb5~Je4afRKzGdjF=<V)lK+JFe;ag?M`ZN;oB*De_2ve#ozo^1Lgf_J#=gUsTv_4ibm}*v3?+Ib(mn#ut`^HUaN<~_2tL5*lC+xqympS3ZCNc;8i)Xu=FSes^Z2-UiBa}U7J}h5e%@}QPsz$y9+W?M1ZWx2cHD-8=<doNgZ0N=CeLwZ7BXE94x`omo_g1fW!k$b1#ls|q7<s2_B3+N@X)9DwvTb13>AWx-;i1k9Ujr1l<1<?z3elD}yqRJU0d7D;pMc^*xt7`|l{3F~L#?$M?R?nJrIS`0w@*ZEU#Pn41{r{<J4&=Eh_cPXW)skSyRzxhV-tFF{APQ!atAp^=<yIy&;_=T5l7s;_x)51b5WSa&COfM%{S7W&@ca0BbL+^;l(o2sJL&>9My=Zdco3N89G8(vGiodoJl)!8&Vha+bx0wNlV3j)n%IsqR5_%3t*?Nr1bU!gJKE^GrXK+3!kDl0@}WE$Cwvh)ujF1_FD^R164{^&?zbt;C>Ss<bGnoVITIKuCzf)rYd6c4e*D*w<e)DqH9CU(2vR$ylXui#ap7EDS?!x>K`E0&RESVkg-R<y5cENb-Q%UkpOa5!S#(X&4jbrTGc^q@d`8FeACl@>W@;~gCtZ!1>lM{OJMXRu0mO?Hqv;<prvC6h1G&5d3C-r&~ayCr_Sn3T-)&^J?Ihg>~P`F>QL_LKptE@Jo5Y*syc_Uj^$6#T^(ja3Z;X;l6s>34VtP9$FnA6>v(a{DmZEYOBx%un$6>F1D5UGh}AYvWz)Epm2cMTODbtp1>_vkI)-~_)mmt-lyb999xp&i7$jXPz;eq0m}4SU+I+L=5L-MK6^+C5jAw@L6eC~-V#X?vWLxilM<7U024Be_H0L<#nxgZ@1{WU~Ypx<}57f=6Vca>ZLWuGJ+Vvu_V)l8C6bqu`vg0v_2m",
    "t62Y0gIh8igfltomF$Zy^KhyaV?j^())l#YX)s@c81V$Df(;K9b&FJZy}=Sn#NAbIotkqPM@*$=bnW_XuxAN}0Y@F+)v@YO5P8S9dI?@$F&3(r?WpGN1Udc+!g={L=+py{sRL;#JNiH*fSb|;j^-c1`?Mn-E3N9b>bii2{RS5&H}O%=l1li2k-)`sfVlS^xZS7I#~vgX0_j67J8LcrER!DtwBBPcV2yUR8IZHG$5MIS3vP93#xPO!)SYWDnmf4JJ4*emb3)E#ortC;KPtm)6LPdiL+;J2QnekX@!G&2Kr9f6EgJcnK&Ar}q=0|JPc6E<>w97Hit=dzWz~K*)i?!<!LtwhbGQc23g9#vfMO})S%s!v{G8I*qql=sPV#4j+rl5%iIIrQ(xxy^40O|3d=TeFY|nOK5Sx~c$|6-Se8c(fjpe*QE*LmUUD8L>?n|piU9WZ@_Mmr>A4tf+TBxxg@ueWz88Q%hC(LF>OvA<?in3PgL(vDP1*#9##;)P8%h^{c`TarGCjabG?4Wd%crb_4(KmJ!YHsUue-kp1Y>*{;P!xx;+KyVcA}rltg^C?&dN=@Jp8UM*-N9+swd}Cp7vLn09)JSDeE)lJhRH1x0)#*{`aDyoFa~FY5(x6M0h4{~01orwZYSj@C>joD>9`#bHX4{fw)c&$n|6j<2tR^ykb_lXU$HT2>yFA9N$6T1SL$f<HF~#^HSSFsMSv<_wbmmW_%le#*wt5UrciQ;6EiGPt}!G~J}E5Bbxi~9@-jL*j7bx>+2C@a$rGZuIkM3ZIz@3W$NoqW(ZZ+<%~FR&Duu%1b=LGyNv67fTAd85mSx`jHfc@{renKtJG!pU?FZ3^rE!j6m234@K3?noPb3Ki7z7GwYi+{&Fukd9Cng3DBJp5(UXv`XlL;yP#t#HL>$fpIs=m?O5lABN+TB0R;tOd%9Whrh9(+_mX1;RYxn+mozomeZe<8r;P>s$Fy-CU9kg*BuXgjceUDms04dlnfAm1D9>>Zd1>U1tKa6`~`ypq3m_~KUj*F}SjroDs!nQs9=CB7DC=4DLsEVkSAKypLYJRCXwWA6YQQ@h7|&%kpUnq4tE$*g9Z<(8gcgiur*1C-WX@P4zU4LF+jhM=o=5HYbj$>V!Au2?1BvTI>%#oK5U0E7I(17FG9|B7r6FQ9fVBE_=`Th4+UZ+hF3G*mcGNwcox7egyb%}b*j!Mj;$?<fWKB3e_p57LJVPwL=7k&C~3HHTch*LgiR^0{&Axl9{&&WXLP2%;j{(2dm&X!qT#R5($bktRdCk7U;1Cei|=t?}{(f6uzC(j!M2W9uy=av9v+x9|C*nvg^P0c%>D*zbVVr2mdKfcod4-|^)59gK?B",
)
_stage_cache = [None, None, None]


def _stage_exp(index):
    value = _stage_cache[index]
    if value is None:
        value = int.from_bytes(base64.b85decode(_STAGE_B85[index]), "big")
        _stage_cache[index] = value
    return value


_SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
_PRIMORIAL_47 = math.prod(_SMALL_PRIMES)


def _jacobi(a, n):
    a %= n
    result = 1
    while a:
        while not a & 1:
            a >>= 1
            if n & 7 in (3, 5):
                result = -result
        a, n = n, a
        if a & 3 == 3 and n & 3 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def _is_prime(n):
    """Baillie-PSW; caller guarantees n odd, non-square, no factor <= 47."""
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    x = pow(2, d, n)
    if x != 1 and x != n - 1:
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    # Strong Lucas test, Selfridge parameters D = 5, -7, 9, -11, ...
    big_d = 5
    while True:
        j = _jacobi(big_d, n)
        if j == -1:
            break
        if j == 0:
            return False
        big_d = -(big_d + 2) if big_d > 0 else -(big_d - 2)
    q = (1 - big_d) // 4
    d = n + 1
    s = (d & -d).bit_length() - 1
    d >>= s
    u = 1
    v = 1
    qk = q
    for bit in bin(d)[3:]:
        u = u * v % n
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if bit == "1":
            a = u + v
            b = big_d * u + v
            u = ((a >> 1) if not a & 1 else (a + n) >> 1) % n
            v = ((b >> 1) if not b & 1 else (b + n) >> 1) % n
            qk = qk * q % n
    if u == 0 or v == 0:
        return True
    for _ in range(s - 1):
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if v == 0:
            return True
    return False


def _rho(n):
    """Pollard-Brent rho as a generator.

    Yields None at two checkpoints (block sizes 1024 and 16384) so the
    caller can interleave Pollard p-1 stages, then yields a proper
    factor. Restarts with the next polynomial constant if a cycle
    closes without splitting n.
    """
    gcd = math.gcd
    c = 1
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r:
                ys = y
                lim = r - k
                if lim > 128:
                    lim = 128
                i = 0
                while i + 4 <= lim:
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    i += 4
                while i < lim:
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    i += 1
                g = gcd(q, n)
                if g != 1:
                    break
                k += 128
            if g == 1:
                r <<= 1
                if r in (1024, 16384):
                    yield None
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
                if g > 1:
                    break
        if g < n:
            yield g
            return
        c += 1


def _hard_factor(n):
    """A proper factor of a composite n with no prime factor <= 47."""
    # A few Fermat steps catch products of two close primes.
    a = math.isqrt(n) + 1
    for _ in range(16):
        b2 = a * a - n
        b = math.isqrt(b2)
        if b * b == b2 and a - b > 1:
            return a - b
        a += 1
    gcd = math.gcd
    # Pollard p-1 stage 1 (bound 1000).
    value = pow(2, _stage_exp(0), n)
    g = gcd(value - 1, n)
    if 1 < g < n:
        return g
    if g == n:
        value = None
    rho = _rho(n)
    factor = next(rho)
    if factor:
        return factor
    # Pollard p-1 stage 2 (bound 6000).
    if value is not None:
        value = pow(value, _stage_exp(1), n)
        g = gcd(value - 1, n)
        if 1 < g < n:
            return g
        if g == n:
            value = None
    factor = next(rho)
    if factor:
        return factor
    # Pollard p-1 stage 3 (bound 12000), then rho to the end.
    if value is not None:
        value = pow(value, _stage_exp(2), n)
        g = gcd(value - 1, n)
        if 1 < g < n:
            return g
    while True:
        factor = next(rho)
        if factor:
            return factor


def sigma(x):
    factors = {}
    # Stack items: (value, multiplicity multiplier, needs trial division).
    # Factors split off a trial-cleaned value, and square roots of one,
    # inherit the "no prime factor <= 47" property.
    stack = [(x, 1, True)]
    while stack:
        m, mult, trial = stack.pop()
        if trial and math.gcd(m, _PRIMORIAL_47) > 1:
            for p in _SMALL_PRIMES:
                if p * p > m:
                    break
                if m % p == 0:
                    e = 0
                    while m % p == 0:
                        m //= p
                        e += 1
                    factors[p] = factors.get(p, 0) + e * mult
                    if m == 1:
                        break
            if m == 1:
                continue
        if m < 2809:
            # No prime factor <= 47 and below 53^2, so m is prime.
            factors[m] = factors.get(m, 0) + mult
            continue
        r = math.isqrt(m)
        if r * r == m:
            stack.append((r, mult * 2, False))
            continue
        if _is_prime(m):
            factors[m] = factors.get(m, 0) + mult
            continue
        f = _hard_factor(m)
        stack.append((f, mult, False))
        stack.append((m // f, mult, False))
    total = 1
    for p, e in factors.items():
        if e == 1:
            total *= p + 1
        elif e == 2:
            total *= p * p + p + 1
        else:
            total *= (pow(p, e + 1) - 1) // (p - 1)
    return total


def main():
    input_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    output_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    names = []
    if os.path.isdir(input_dir):
        names = [name for name in os.listdir(input_dir) if name.endswith(".in")]
    if names:
        name = sorted(names)[0]
        with open(os.path.join(input_dir, name), "rb") as handle:
            data = handle.read()
    else:
        name = "stdin.in"
        data = sys.stdin.buffer.read()
    numbers = list(map(int, data.split()))
    count = numbers[0] if numbers else 0
    cache = {}
    lines = []
    for x in numbers[1:1 + count]:
        value = cache.get(x)
        if value is None:
            value = cache[x] = sigma(x)
        lines.append(str(value))
    text = "\n".join(lines) + "\n"
    if names:
        os.makedirs(output_dir, exist_ok=True)
        out_name = name[:-3] + ".out"
        with open(os.path.join(output_dir, out_name), "w") as handle:
            handle.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
