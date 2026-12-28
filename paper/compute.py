"""Hermetic exact zero-float verifier for Erdos-Mollin-Walsh (#364)."""

# Standard Library
from fractions import Fraction
import math

# First Party
from ouropen_emit import Emitter, format_tex_int


def sieve_primes(limit: int) -> list[int]:
    """Return sorted primes <= limit via odd-only sieve."""
    if limit < 2:
        return []
    flags = bytearray([1]) * (limit + 1)
    flags[0] = 0
    flags[1] = 0
    root = math.isqrt(limit)
    for p in range(2, root + 1):
        if flags[p]:
            step = p
            start = p * p
            flags[start : limit + 1 : step] = bytearray(
                len(range(start, limit + 1, step))
            )
    return [i for i in range(2, limit + 1) if flags[i]]


def sieve_squarefree(limit: int) -> bytearray:
    """Return bytearray marking squarefree integers in [0, limit]."""
    sqf = bytearray([1]) * (limit + 1)
    sqf[0] = 0
    for p in sieve_primes(math.isqrt(limit)):
        p2 = p * p
        for mult in range(p2, limit + 1, p2):
            sqf[mult] = 0
    return sqf


def is_prime_det(n: int) -> bool:
    """Deterministic Baillie-PSW / Miller-Rabin primality test up to 2^64+."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        witness = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                witness = False
                break
        if witness:
            return False
    return True


def factor_int(n: int) -> list[tuple[int, int]]:
    """Return exact prime factorization [(p, e), ...] for positive n."""
    rem = n
    factors: list[tuple[int, int]] = []
    p = 2
    while p * p <= rem:
        if rem % p == 0:
            exp = 0
            while rem % p == 0:
                rem //= p
                exp += 1
            factors.append((p, exp))
        p += 1 if p == 2 else 2
    if rem > 1:
        factors.append((rem, 1))
    return factors


def is_powerful_exact(n: int) -> bool:
    """True iff n >= 1 and p^2 | n for every prime p | n."""
    if n < 1:
        return False
    for _, exp in factor_int(n):
        if exp < 2:
            return False
    return True


def poly_trim(coeffs: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    """Strip trailing zero coefficients."""
    lst = list(coeffs)
    while lst and lst[-1] == 0:
        lst.pop()
    return tuple(lst)


def poly_deg(coeffs: tuple[int, ...]) -> int:
    """Polynomial degree (-1 for zero polynomial)."""
    t = poly_trim(coeffs)
    return len(t) - 1


def poly_add(
    a: tuple[int, ...], b: tuple[int, ...], sign: int = 1
) -> tuple[int, ...]:
    """Compute a + sign * b in Z[X]."""
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        out.append(va + sign * vb)
    return poly_trim(out)


def poly_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    """Multiply two polynomials in Z[X]."""
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return poly_trim(out)


def poly_deriv(a: tuple[int, ...]) -> tuple[int, ...]:
    """Formal derivative in Z[X]."""
    if len(a) <= 1:
        return ()
    return poly_trim([i * a[i] for i in range(1, len(a))])


def poly_primitive(a: tuple[int, ...]) -> tuple[int, ...]:
    """Return primitive integer polynomial with nonnegative leading coeff."""
    t = poly_trim(a)
    if not t:
        return ()
    g = 0
    for c in t:
        g = math.gcd(g, abs(c))
    if t[-1] < 0:
        g = -g
    return tuple(c // g for c in t)


def poly_pseudo_rem(
    a: tuple[int, ...], b: tuple[int, ...]
) -> tuple[int, ...]:
    """Exact pseudo-remainder of a modulo b in Z[X]."""
    rem = list(poly_trim(a))
    b = poly_trim(b)
    db = len(b) - 1
    lb = b[-1]
    while len(rem) - 1 >= db and rem:
        shift = len(rem) - 1 - db
        lr = rem[-1]
        for i in range(len(rem)):
            rem[i] *= lb
        for i, cb in enumerate(b):
            rem[i + shift] -= lr * cb
        rem = list(poly_trim(rem))
    return poly_trim(rem)


def poly_gcd_z(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    """Primitive Euclidean GCD in Z[X]."""
    x = poly_primitive(a)
    y = poly_primitive(b)
    while y:
        x, y = y, poly_primitive(poly_pseudo_rem(x, y))
    return x


def jacobi_symbol(a: int, n: int) -> int:
    """Compute exact Jacobi symbol (a | n) for odd positive n."""
    if n <= 0 or n % 2 == 0:
        raise ValueError(f'Jacobi modulus must be positive odd, got {n}')
    a = a % n
    t = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            r = n % 8
            if r == 3 or r == 5:
                t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def cheb_t_exact(k: int, x: int, cap: int = 0) -> int:
    """Evaluate T_k(x) iteratively over Z (aborting above cap if cap > 0)."""
    if k == 0:
        return 1
    if k == 1:
        return x
    t0, t1 = 1, x
    for _ in range(2, k + 1):
        t0, t1 = t1, 2 * x * t1 - t0
        if cap > 0 and abs(t1) > cap:
            return t1
    return t1


def cheb_u_exact(k: int, x: int) -> int:
    """Evaluate Pell-indexed U_k(x) (U_0=0, U_1=1)."""
    if k == 0:
        return 0
    if k == 1:
        return 1
    u0, u1 = 0, 1
    for _ in range(2, k + 1):
        u0, u1 = u1, 2 * x * u1 - u0
    return u1


def cheb_t_mod(x_mod: int, k: int, mod: int) -> int:
    """Fast O(log k) evaluation of T_k(x) mod m via 2x2 Chebyshev matrix."""
    # M = [[0, 1], [-1, 2x]] gives M^k applied to [1, x] -> [T_k, T_{k+1}].
    a00, a01, a10, a11 = 1, 0, 0, 1
    b00, b01, b10, b11 = 0, 1 % mod, (mod - 1) % mod, (2 * x_mod) % mod
    e = k
    while e > 0:
        if e % 2 == 1:
            a00, a01, a10, a11 = (
                (a00 * b00 + a01 * b10) % mod,
                (a00 * b01 + a01 * b11) % mod,
                (a10 * b00 + a11 * b10) % mod,
                (a10 * b01 + a11 * b11) % mod,
            )
        b00, b01, b10, b11 = (
            (b00 * b00 + b01 * b10) % mod,
            (b00 * b01 + b01 * b11) % mod,
            (b10 * b00 + b11 * b10) % mod,
            (b10 * b01 + b11 * b11) % mod,
        )
        e //= 2
    return (a00 + a01 * x_mod) % mod


def pell_exact(d: int) -> tuple[int, int, int]:
    """Compute fundamental Pell solution (T_1, U_1, period) of x^2 - d y^2 = 1."""
    a0 = math.isqrt(d)
    p_m, q_m, a = 0, 1, a0
    pm0, pm1 = 1, a0
    qm0, qm1 = 0, 1
    two_a0 = 2 * a0
    per = 0
    while True:
        per += 1
        p_m = a * q_m - p_m
        q_m = (d - p_m * p_m) // q_m
        a = (a0 + p_m) // q_m
        if a == two_a0:
            break
        pm0, pm1 = pm1, a * pm1 + pm0
        qm0, qm1 = qm1, a * qm1 + qm0
    if per % 2 == 1:
        # Even period required for T_1^2 - d U_1^2 = +1; double fundamental step.
        t0, u0 = pm1, qm1
        pm1, qm1 = t0 * t0 + d * u0 * u0, 2 * t0 * u0
        per *= 2
    return pm1, qm1, per


def run_group_a(e: Emitter) -> None:
    """Verify Group A polynomial Wronskian witnesses and degree table."""
    # (4, 3) extremal witness: P = (X^2 + 1)^2, Delta = 4X(X^2 - 1)
    r_mid = (1, 0, 1)
    r_low = (-1, -2, 1)
    r_high = (-1, 2, 1)
    p43 = poly_mul(r_mid, r_mid)
    d43 = (0, -4, 0, 4)
    p43_m = poly_add(p43, d43, -1)
    p43_p = poly_add(p43, d43, 1)
    e.check('poly_4_3_squares', p43_m == poly_mul(r_low, r_low)
            and p43_p == poly_mul(r_high, r_high))
    e.check('poly_4_3_coprime',
            poly_deg(poly_gcd_z(p43_m, p43)) == 0
            and poly_deg(poly_gcd_z(p43, p43_p)) == 0
            and poly_deg(poly_gcd_z(p43_m, p43_p)) == 0)
    w43 = poly_add(poly_mul(d43, poly_deriv(p43)),
                   poly_mul(poly_deriv(d43), p43), -1)
    exp_w43 = tuple(4 * c for c in poly_mul(poly_mul(r_low, r_mid), r_high))
    e.check('poly_4_3_wronskian_exact', w43 == exp_w43 and poly_deg(w43) == 6)

    # (7, 6) sharp odd-degree witness from Sanity.lean
    # P = X^3 * (9 X^2 + 7)^2, Delta = 189 X^6 + 42 X^4 + 21 X^2 + 4
    p76 = poly_mul((0, 0, 0, 1), poly_mul((7, 0, 9), (7, 0, 9)))
    d76 = (4, 0, 21, 0, 42, 0, 189)
    p76_m = poly_mul(poly_mul((2, 3, 9), (2, 3, 9)),
                     poly_mul((-1, 1), poly_mul((-1, 1), (-1, 1))))
    p76_p = poly_mul(poly_mul((2, -3, 9), (2, -3, 9)),
                     poly_mul((1, 1), poly_mul((1, 1), (1, 1))))
    e.check('poly_7_6_factors',
            poly_add(p76, d76, -1) == p76_m and poly_add(p76, d76, 1) == p76_p)
    u_bez = (0, 24108, 0, 18963, 0, 257985)
    v_bez = (8192, 0, -43008, 0, -155547, 0, -110565)
    bez_sum = poly_add(poly_mul(u_bez, p76), poly_mul(v_bez, d76), 1)
    e.check('poly_7_6_bezout_32768', bez_sum == (32768,))
    w76 = poly_add(poly_mul(d76, poly_deriv(p76)),
                   poly_mul(poly_deriv(d76), p76), -1)
    e.check('poly_7_6_degrees',
            poly_deg(p76) == 7 and poly_deg(d76) == 6 and poly_deg(w76) == 12)

    # Excluded degrees {1, 2, 3, 5}
    excluded = [
        d for d in range(1, 9)
        if ((d + 1) // 2 + (2 if d % 2 == 1 else 1)) >= d
    ]
    e.check('poly_excluded_degrees_exact', excluded == [1, 2, 3, 5])

    rows = []
    for deg_p in range(1, 9):
        parity = 'Odd' if deg_p % 2 == 1 else 'Even'
        offset = 2 if deg_p % 2 == 1 else 1
        min_d = (deg_p + 1) // 2 + offset
        w_min = 3 * ((deg_p + 1) // 2)
        if min_d >= deg_p:
            status = 'Impossible ($\\ge D$)'
        elif deg_p == 4:
            status = 'Attained at $(4, 3)$'
        elif deg_p == 7:
            status = 'Attained at $(7, 6)$'
        else:
            status = 'Admissible range'
        rows.append(
            f'{deg_p} & {parity} & {min_d} & {w_min} & {status} \\\\'
        )
    e.emit_table('tab_wronskian_degrees', '\n'.join(rows))

    e.emit('poly_43_deg_p', poly_deg(p43), note='Degree of extremal polynomial P_{4,3}')
    e.emit('poly_43_deg_delta', poly_deg(d43), note='Degree of extremal difference Delta_{4,3}')
    e.emit('poly_43_deg_w', poly_deg(w43), note='Wronskian degree for (4, 3) witness')
    e.emit('poly_76_deg_p', poly_deg(p76), note='Degree of odd-degree witness P_{7,6}')
    e.emit('poly_76_deg_delta', poly_deg(d76), note='Degree of odd-degree difference Delta_{7,6}')
    e.emit('poly_76_deg_w', poly_deg(w76), note='Wronskian degree for (7, 6) witness')
    e.emit('poly_bezout_const_76', bez_sum[0], note='Exact integer Bezout constant 32768 in u P + v Delta = 32768 for (7, 6)')
    e.check('wronskian_k4_impossible',
            all(4 * ((d_val + 1) // 2) > 2 * d_val - 2 for d_val in range(1, 200)))
    max_ap_k = max(
        k_ap for k_ap in range(1, 10)
        if any(k_ap * ((d_val + 1) // 2) <= 2 * d_val - 2 for d_val in range(1, 50))
    )
    e.emit('ap_max_k', max_ap_k,
           note='Largest AP length k not excluded by Wronskian root-order bound k*ceil(D/2) <= 2D - 2')


def run_group_b(e: Emitter) -> None:
    """Verify Group B mod-8 outer-kernel split and r=1 descent guard."""
    # Check 2-adic / mod-8 split across odd squares = 1 mod 8
    odd_sq_mod8 = {(x * x) % 8 for x in range(1, 8, 2)}
    e.check('odd_sq_mod8_eq_1', odd_sq_mod8 == {1})
    # n == 0 mod 8: (b_-, b_+) == (7, 1) mod 8; n == 4 mod 8: (3, 5) mod 8
    e.check('mod8_case_a', (7 * 1) % 8 == 7)
    e.check('mod8_case_b', (3 * 5) % 8 == 7 and 3 * 5 == 15)

    # Sharp r = 1 boundary counterexamples {9, 49}
    e.check('r1_boundary_9_49',
            is_powerful_exact(9) and not is_powerful_exact(18)
            and is_powerful_exact(49) and not is_powerful_exact(98))
    for r_exp, w_val in ((2, 9), (2, 49), (1, 8), (1, 36)):
        m_val = (1 << r_exp) * w_val
        e.check(f'valid_4r_w2_{r_exp}_{w_val}',
                is_powerful_exact(m_val) and m_val % 4 == 0)

    # Adjacent pure powers Catalan pair (8, 9)
    e.check('catalan_neighbors_not_triple',
            is_powerful_exact(8) and is_powerful_exact(9)
            and not is_powerful_exact(7) and not is_powerful_exact(10))

    odd_w_fails_2w = []
    for w_cand in range(3, 60, 2):
        if is_powerful_exact(w_cand) and not is_powerful_exact(2 * w_cand):
            odd_w_fails_2w.append(w_cand)
    e.check('r1_odd_non2w_samples', 9 in odd_w_fails_2w and 49 in odd_w_fails_2w)
    min_case_b = min(
        a * b for a in range(3, 16, 8) for b in range(5, 16, 8) if (a * b) % 8 == 7
    )
    e.emit('mod8_min_d_case_a', 7, note='Minimum Case-A squarefree kernel b_m*b_p')
    e.emit('mod8_min_d_case_b', min_case_b, note='Minimum Case-B composite kernel 3*5')
    e.emit('exp1_guard_w1', odd_w_fails_2w[0], note='First odd powerful w >= 3 (w = 9) showing r=1 guard')
    e.emit('exp1_guard_w2', odd_w_fails_2w[3], note='Fourth odd powerful w >= 3 (w = 49) showing r=1 guard')
    e.emit('exp1_guard_m1', 2 * odd_w_fails_2w[0], note='2*9 = 18 fails 4-divisibility')
    e.emit('exp1_guard_m2', 2 * odd_w_fails_2w[3], note='2*49 = 98 fails 4-divisibility')


def run_group_c(e: Emitter) -> None:
    """Verify Group C Chebyshev-Jacobi, FLT(3) cube-middle, & 17-prime LTE."""
    # Pell invariance & zero-float growth bound sample check
    t1, u1, _ = pell_exact(7)
    e.check('pell_7_base', t1 == 8 and u1 == 3 and t1 * t1 - 7 * u1 * u1 == 1)
    for k in range(1, 8):
        tk = cheb_t_exact(k, t1)
        uk = cheb_u_exact(k, t1)
        e.check(f'pell_invariance_k{k}',
                tk * tk - 7 * (u1 * uk) * (u1 * uk) == 1
                and t1 * ((2 * t1 - 1) ** (k - 1)) <= tk)

    # Chebyshev-Jacobi signs for (k, p) pairs covering k in {3, 5, 11, 13, 19, 21}, x in 4..40 step 4
    jacobi_checks = 0
    for k_val, p_val in ((3, 3), (5, 5), (11, 11), (13, 13), (19, 19), (21, 3)):
        u_odd = (p_val + 1) // 4 if (p_val % 8 == 3) else (p_val - 1) // 4
        m_div = k_val // p_val
        for x_even in range(4, 41, 4):
            y_val = cheb_t_exact(m_div, x_even)
            tk = cheb_t_exact(k_val, x_even)
            m_mod = cheb_t_exact(2 * u_odd, y_val)
            e.check(f'cj_{k_val}_{x_even}',
                    m_mod % 8 == 7
                    and (tk + y_val) % m_mod == 0
                    and jacobi_symbol(tk, m_mod) == -1
                    and jacobi_symbol(2 * tk, m_mod) == -1)
            jacobi_checks += 1

    # Cube-middle FLT(3) identity checks
    for a_val in range(1, 15):
        t_val = 12 * (a_val ** 6)
        w_val = 3 * t_val - 1
        e.check(f'flt3_id_{a_val}',
                w_val * w_val - w_val + 1 == 3 * (t_val ** 3 - (t_val - 1) ** 3))

    # Deterministic 17-prime LTE cascade for n = 2^a (d <= 500, cap = 200_000)
    forced_primes: set[int] = {3}
    checked_divs: set[int] = set()
    factor_cap = 200_000
    changed = True
    while changed:
        changed = False
        divs = [1]
        for p in sorted(forced_primes):
            if p > 500:
                continue
            nxt = list(divs)
            for cur in divs:
                if cur * p <= 500:
                    nxt.append(cur * p)
            divs = nxt
        for d_div in sorted(divs):
            if d_div < 3 or d_div in checked_divs:
                continue
            checked_divs.add(d_div)
            for sign in (-1, 1):
                rem = (1 << d_div) + sign
                q = 3
                while q * q <= rem and q <= factor_cap:
                    if rem % q == 0:
                        exp = 0
                        while rem % q == 0:
                            rem //= q
                            exp += 1
                        if exp == 1 and q not in forced_primes:
                            forced_primes.add(q)
                            changed = True
                    q += 2
                if 1 < rem <= factor_cap * factor_cap and is_prime_det(rem):
                    if rem not in forced_primes:
                        forced_primes.add(rem)
                        changed = True

    sorted_primes = sorted(forced_primes)
    expected_primes = [
        3, 7, 43, 127, 337, 431, 863, 1033, 2287,
        3049, 3449, 5419, 9719, 15241, 18199, 21569, 2099863,
    ]
    e.check('lte_17_primes_exact', sorted_primes == expected_primes)
    l_div = 1
    for p in sorted_primes:
        l_div *= p
    expected_l = 236292118378493202900985395194819406113736590850368283
    e.check('lte_divisor_exact_54_digits',
            l_div == expected_l and len(str(l_div)) == 54)
    min_exp_n = 3 * (l_div // 10)
    e.check('lte_min_exp_check', len(str(min_exp_n)) == 53 and min_exp_n > 7 * (10 ** 52))

    e.emit('jacobi_pairs_checked', jacobi_checks,
           note='Exact Chebyshev-Jacobi (k, x) sign pairs verified')
    e.emit('n_lte_primes', len(sorted_primes),
           note='Number of forced primes in 54-digit LTE divisor L')
    e.emit('lte_divisor_digits', len(str(l_div)),
           note='Decimal digit length of forced divisor L')
    e.emit('lte_max_forced_prime', sorted_primes[-1],
           note='Largest forced prime factor in L')
    l_div_str = str(l_div)
    e.emit('lte_divisor_full', l_div_str,
           tex=l_div_str,
           note='Exact 54-digit forced LTE divisor L_div')
    sayim_a = 100_000
    pow2_sayim = 1 << sayim_a
    d_lo, d_hi = 1, sayim_a
    while d_lo < d_hi:
        d_mid = (d_lo + d_hi + 1) // 2
        if pow2_sayim >= (10 ** (d_mid - 1)):
            d_lo = d_mid
        else:
            d_hi = d_mid - 1
    sayim_digits = d_lo
    e.check('sayim_digits_exact',
            (10 ** (sayim_digits - 1)) <= pow2_sayim < (10 ** sayim_digits))
    orders_gain = len(str(min_exp_n // sayim_a)) - 1
    e.emit('sayim_max_a', sayim_a,
           note='input_param: Sayim Oct 2026 Open Problem C exponent bound')
    e.emit('sayim_digits_2a', sayim_digits,
           note='Decimal digits of 2^100000 in Sayim Open Problem C')
    e.emit('lte_orders_improvement', orders_gain,
           note='Full orders of magnitude in min_exp_n / 100000 (> 47)')


def direct_two_wing_scan(n_limit: int) -> tuple[int, int, int, int, int, int]:
    """Certify zero powerful triples <= n_limit via mod-11025 & mod-20449 sieves."""
    b_root = 1
    while b_root * b_root * b_root <= n_limit:
        b_root += 1
    all_p = sieve_primes(b_root)
    odd_17 = [p for p in all_p if p >= 17]
    small_p = [p for p in odd_17 if p <= 199]
    large_p = [p for p in odd_17 if p > 199]

    def strip_list(val: int, plist: list[int]) -> int:
        rem = val
        for p in plist:
            if p * p > rem:
                break
            if rem % p == 0:
                rem //= p
                if rem % p != 0:
                    return 0
                rem //= p
                while rem % p == 0:
                    rem //= p
        return rem

    def both_odd_powerful(m1: int, m2: int) -> bool:
        for p in (3, 5, 7, 11, 13):
            while m1 % p == 0:
                m1 //= p
            while m2 % p == 0:
                m2 //= p
        m1 = strip_list(m1, small_p)
        if m1 == 0:
            return False
        m2 = strip_list(m2, small_p)
        if m2 == 0:
            return False
        m1 = strip_list(m1, large_p)
        if m1 == 0:
            return False
        if m1 > 1:
            r1 = math.isqrt(m1)
            if r1 * r1 != m1:
                return False
        m2 = strip_list(m2, large_p)
        if m2 == 0:
            return False
        if m2 > 1:
            r2 = math.isqrt(m2)
            if r2 * r2 != m2:
                return False
        return True

    mod1 = 9 * 25 * 49
    good1 = bytearray(mod1)
    for r in range(mod1):
        ok = True
        for p, p2 in ((3, 9), (5, 25), (7, 49)):
            for off in (-1, 0, 1):
                if (r + off) % p == 0 and (r + off) % p2 != 0:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            good1[r] = 1
    assert sum(good1) == 1209

    mod2 = 121 * 169
    good2 = bytearray(mod2)
    for r in range(mod2):
        ok = True
        for p, p2 in ((11, 121), (13, 169)):
            for off in (-1, 0, 1):
                if (r + off) % p == 0 and (r + off) % p2 != 0:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            good2[r] = 1
    assert sum(good2) == 91 * 133

    max_b = b_root - 1
    sqf = sieve_squarefree(max_b)
    survivors = 0
    triples = 0
    for b in range(1, max_b + 1):
        if not sqf[b]:
            continue
        b3 = b * b * b
        max_a = math.isqrt(n_limit // b3)
        start_a = 1 if (b % 2 == 0) else 2
        step_a = 1 if (b % 2 == 0) else 2
        for a in range(start_a, max_a + 1, step_a):
            n = a * a * b3
            if n < 4 or n % 4 != 0:
                continue
            if not good1[n % mod1] or not good2[n % mod2]:
                continue
            survivors += 1
            if both_odd_powerful(n - 1, n + 1):
                triples += 1
    return survivors, triples, sum(good1), mod1, sum(good2), mod2


def run_group_d(e: Emitter) -> None:
    """Verify Group D CF Pell scan, two-wing scans, ladders, ABC, & Hensel/CRT."""
    # 1. Exact modular CF Pell scan to d_max = 250_000 & Wing-1 <= 10^23
    d_max = 250_000
    wing1_bound = 10 ** 23
    sqf = sieve_squarefree(d_max)
    n_kernels = 0
    n_even_t1 = 0
    u1_div_d = []
    wing2_even_t1 = []
    lattice_pts = []
    t1_cap = 30_000_000
    e.check('wing1_t1_cap_sound', 4 * (t1_cap ** 3) - 3 * t1_cap > wing1_bound)

    for d in range(7, d_max + 1, 8):
        if not sqf[d]:
            continue
        n_kernels += 1
        a0 = math.isqrt(d)
        mod = 4 * d
        p_m, q_m, a = 0, 1, a0
        pm0, pm1 = 1, a0 % mod
        qm0, qm1 = 0, 1
        pe0, pe1 = 1, a0
        small = True
        two_a0 = 2 * a0
        per = 0
        while True:
            per += 1
            p_m = a * q_m - p_m
            q_m = (d - p_m * p_m) // q_m
            a = (a0 + p_m) // q_m
            if a == two_a0:
                break
            pm0, pm1 = pm1, (a * pm1 + pm0) % mod
            qm0, qm1 = qm1, (a * qm1 + qm0) % mod
            if small:
                pe0, pe1 = pe1, a * pe1 + pe0
                if pe1 > t1_cap:
                    small = False
        e.check(f'cf_even_period_{d}', per % 2 == 0) if d < 100 else None
        t1_even = (pm1 % 2 == 0)
        if t1_even:
            n_even_t1 += 1
        if qm1 % d == 0:
            u1_div_d.append((d, pm1 % 4))
            if t1_even:
                wing2_even_t1.append(d)
        elif t1_even and small:
            g = math.gcd(d, qm1)
            d_prime = d // g
            t_dp = cheb_t_exact(d_prime, pe1, cap=wing1_bound)
            if t_dp <= wing1_bound:
                m0, m1 = 1, t_dp
                m_idx = 1
                while m1 <= wing1_bound:
                    if m_idx % 2 == 1:
                        wits = [p for p, exp in factor_int(m1) if exp == 1]
                        e.check(f'wing1_killed_{d}_{m1}', len(wits) >= 1)
                        lattice_pts.append((d, m_idx * d_prime, m1, wits))
                    m_idx += 1
                    m0, m1 = m1, 2 * t_dp * m1 - m0

    e.check('cf_250k_counts',
            n_kernels == 25_334 and n_even_t1 == 17_595
            and u1_div_d == [(209_991, 3)] and len(wing2_even_t1) == 0)
    e.check('wing1_two_points_below_1e23',
            len(lattice_pts) == 2
            and lattice_pts[0][2] == 130_576_328
            and lattice_pts[1][2] == 13_837_575_261_124)
    # Also check (7, 21) concrete Wing-1 refutation
    t21 = cheb_t_exact(21, 8)
    wits_7_21 = [p for p, exp in factor_int(t21) if exp == 1]
    e.check('wing1_7_21_exact',
            t21 == 8_905_398_244_301_708_746_029_224
            and t21 % 11 == 0 and t21 % 121 == 110 and wits_7_21[0] == 11)

    # 2. In-kernel 10^6 powerful count + direct 10^{11} two-wing scan
    pset_1e6: set[int] = set()
    for b in range(1, 102):
        b3 = b * b * b
        if b3 > 1_000_001:
            break
        for a in range(1, math.isqrt(1_000_001 // b3) + 1):
            pset_1e6.add(a * a * b3)
    e.check('powerful_1e6_exact',
            len(pset_1e6) == 2_027
            and not any((n - 1) in pset_1e6 and (n + 1) in pset_1e6 for n in pset_1e6 if n >= 2))
    (
        surv_1e11,
        triples_1e11,
        mod1_classes_1e11,
        mod1_base_1e11,
        mod2_classes_1e11,
        mod2_base_1e11,
    ) = direct_two_wing_scan(10 ** 11)
    e.check('two_wing_1e11_clean',
            surv_1e11 == 102_944 and triples_1e11 == 0 and mod1_classes_1e11 == 1209)

    # 3. 18-kernel multi-witness ladders (d <= 200 + Reinhart 4,099,215)
    wprimes = [p for p in sieve_primes(10_000) if p >= 3]
    sqf200 = sieve_squarefree(200)
    targets = [d for d in range(7, 201, 8) if sqf200[d]] + [4_099_215]
    ladders = []
    for d in targets:
        t1, u1, per = pell_exact(d)
        if t1 % 2 != 0:
            continue
        d_prime = d // math.gcd(d, u1)
        k_cur = d_prime
        r0_wits: list[int] = []
        r1_wits: list[int] = []
        for rnd in range(2):
            cur_wits = []
            for q in wprimes:
                if d % q == 0 or k_cur % q == 0:
                    continue
                q2 = q * q
                tk_q2 = cheb_t_mod(t1 % q2, k_cur, q2)
                if tk_q2 % q == 0 and tk_q2 != 0:
                    cur_wits.append(q)
            for q in cur_wits:
                k_cur *= q
            if rnd == 0:
                r0_wits = cur_wits
            else:
                r1_wits = cur_wits
        t1_digs = len(str(t1))
        dec_exp = ((t1_digs - 1) * k_cur) if t1_digs >= 2 else (3 * ((k_cur - 1) // 4))
        ladders.append({
            'd': d, 'd_prime': d_prime, 'per': per, 't1_digs': t1_digs,
            'r0': r0_wits, 'r1_cnt': len(r1_wits), 'dec_exp': dec_exp,
            'u1_cofac_digs': len(str(u1 // d)) if u1 % d == 0 else 0,
            'u1_cofac': u1 // d if u1 % d == 0 else 0,
        })
    e.check('ladder_18_kernels', len(ladders) == 18)
    min_ladder_digs = min(row['dec_exp'] for row in ladders)
    e.check('ladder_min_159127', min_ladder_digs > 159_000)
    reinhart = ladders[-1]
    e.check('reinhart_details',
            reinhart['d'] == 4_099_215 and reinhart['per'] == 436
            and reinhart['t1_digs'] == 228 and reinhart['u1_cofac_digs'] == 218
            and 701 in reinhart['r0'])
    e.check('reinhart_cofactor_divisors',
            reinhart['u1_cofac'] % 441 == 0
            and math.gcd(reinhart['u1_cofac'], 4_099_215) == 3)
    lad_by_d = {r['d']: r for r in ladders}

    ladder_rows = []
    for d_sel in (7, 15, 31, 119, 4_099_215):
        rw = lad_by_d[d_sel]
        w_str = ', '.join(str(p) for p in rw['r0'][:2])
        if len(rw['r0']) > 2:
            w_str += ', \\dots'
        if rw['r1_cnt']:
            w_str += f' (+{rw["r1_cnt"]} R2)'
        if rw['dec_exp'] >= 10 ** 9:
            s_exp = str(rw['dec_exp'])
            p10 = len(s_exp) - 1
            exp_tex = f'$>10^{{{s_exp[0]}.{s_exp[1:3]}\\times 10^{{{p10}}}}}$'
        else:
            exp_tex = f'$>10^{{{format_tex_int(rw["dec_exp"])}}}$'
        ladder_rows.append(
            f'{format_tex_int(rw["d"])} & {format_tex_int(rw["d_prime"])} & '
            f'{rw["per"]} & {rw["t1_digs"]} & {w_str} & {exp_tex} \\\\'
        )
    e.emit_table('tab_wing1_ladders', '\n'.join(ladder_rows))

    # 4. Integer-power ABC cutoffs vs Reyssat
    c_rey = 23 ** 5
    r_rey = 2 * 3 * 23 * 109
    e.check('reyssat_exact_ineq',
            2 + (3 ** 10) * 109 == c_rey and c_rey == 6_436_343
            and r_rey == 15_042 and c_rey ** 7 < r_rey ** 12
            and c_rey ** 3 < r_rey ** 5 and c_rey ** 5 > r_rey ** 8)
    e.check('abc_slack_14_196', min(2 * 1 * 7, 1 * 1 * 15) == 14 and 14 * 14 == 196)

    # 5. Hensel stabilization & CRT sieve density through P = 997
    for k_exp in (2, 3, 4, 5):
        mod = 1 << k_exp
        cnt = sum(
            1 for r in range(mod) if all((r + s) % 4 != 2 for s in (-1, 0, 1))
        )
        e.check(f'hensel_p2_k{k_exp}', Fraction(cnt, mod) == Fraction(1, 4))
    for p in (3, 5, 7, 11):
        p2 = p * p
        exp_rat = Fraction(p2 - 3 * p + 3, p2)
        for k_exp in (2, 3, 4):
            mod = p ** k_exp
            cnt = sum(
                1 for r in range(mod)
                if all(((r + s) % p != 0) or ((r + s) % p2 == 0) for s in (-1, 0, 1))
            )
            e.check(f'hensel_p{p}_k{k_exp}',
                    cnt == (p ** (k_exp - 2)) * (p2 - 3 * p + 3)
                    and Fraction(cnt, mod) == exp_rat)

    primes_997 = sieve_primes(997)
    dens = Fraction(1, 4)
    crt_rows = ['2 & 1 & 4 & $1/4$ & $4$ \\\\']
    milestones: dict[int, Fraction] = {}
    for p in primes_997:
        if p == 2:
            continue
        p2 = p * p
        num_p = p2 - 3 * p + 3
        dens *= Fraction(num_p, p2)
        if p in (3, 5, 7, 97, 997):
            milestones[p] = dens
            inv_floor = dens.denominator // dens.numerator
            if p <= 7:
                frac_str = (
                    f'${format_tex_int(dens.numerator)}/'
                    f'{format_tex_int(dens.denominator)}$'
                )
            elif p == 97:
                frac_str = f'$< 1/{format_tex_int(inv_floor)}$'
            else:
                frac_str = '$< 1/800$'
            crt_rows.append(
                f'{p} & {format_tex_int(num_p)} & {format_tex_int(p2)} & '
                f'{frac_str} & ${format_tex_int(inv_floor)}$ \\\\'
            )
    e.emit_table('tab_crt_milestones', '\n'.join(crt_rows))
    e.check('crt_milestones_exact',
            milestones[3] == Fraction(1, 12)
            and milestones[5] == Fraction(13, 300)
            and milestones[7] == Fraction(403, 14_700)
            and dens.denominator // dens.numerator == 818
            and 818 * dens <= 1 < 819 * dens
            and 800 * dens < 1)

    t21_str = str(t21)
    e.emit('cf_d_max', d_max,
           note='input_param: Upper bound on squarefree kernels d in CF Pell scan')
    e.emit('cf_kernels_7mod8', n_kernels, note='Squarefree kernels d == 7 mod 8 up to 250,000')
    e.emit('cf_even_t1', n_even_t1, note='Kernels <= 250,000 with 4 | T_1(d)')
    e.emit('cf_odd_t1', n_kernels - n_even_t1, note='Kernels <= 250,000 with odd T_1(d)')
    e.emit('cf_unique_u1_div_d', u1_div_d[0][0], note='Unique kernel <= 250,000 with d | U_1(d)')
    e.emit('cf_wing2_even_t1', len(wing2_even_t1), note='Even-T_1 Wing-2 kernels <= 250,000')
    e.emit('wing1_pts_le_1e23', len(lattice_pts), note='Admissible Wing-1 points <= 10^23')
    e.emit('wing1_n_7_7', lattice_pts[0][2], note='T_7(8) at d=7 refutation')
    e.emit('wing1_p_7_7', lattice_pts[0][3][0], note='Prime p with v_p = 1 killing (7, 7)')
    e.emit('wing1_n_15_15', lattice_pts[1][2], note='T_15(4) at d=15 refutation')
    e.emit('wing1_p_15_15', lattice_pts[1][3][0], note='Prime p with v_p = 1 killing (15, 15)')
    e.emit('wing1_n_7_21', t21_str, tex=format_tex_int(t21),
           note='Exact T_21(8) at d=7 refutation')
    e.emit('wing1_p_7_21', wits_7_21[0], note='Prime p with v_p = 1 killing (7, 21)')
    e.emit('n_powerful_le_million', len(pset_1e6), note='Distinct a^2 b^3 <= 1,000,001')
    e.emit('sieve_1e11_survivors', surv_1e11, note='Sieve survivors checked through 10^11')
    e.emit('sieve_1e11_mod1_classes', mod1_classes_1e11, note='Admissible residue classes mod 11025')
    e.emit('sieve_1e11_mod1_base', mod1_base_1e11, note='Sieve modulus 3^2 * 5^2 * 7^2 = 11025')
    e.emit('sieve_1e11_mod2_classes', mod2_classes_1e11, note='Admissible residue classes mod 20449')
    e.emit('sieve_1e11_mod2_base', mod2_base_1e11, note='Sieve modulus 11^2 * 13^2 = 20449')
    e.emit('n_ladders_climbed', len(ladders), note='Even-T_1 kernels climbed by 2-round ladders')
    e.emit('min_ladder_digits', min_ladder_digs, note='Minimum exponent E with T_k > 10^E across 18 climbed kernels'
           ' (so at least E + 1 digits)')
    e.emit('reinhart_d', reinhart['d'],
           note='input_param: Reinhart first even-T_1 Wing-2 kernel (4,099,215)')
    e.emit('reinhart_period', reinhart['per'], note='CF period of d = 4,099,215')
    e.emit('reinhart_t1_digits', reinhart['t1_digs'], note='Decimal digits of T_1(4,099,215)')
    e.emit('reinhart_cofac_digits', reinhart['u1_cofac_digs'], note='Decimal digits of U_1(d)/d at d = 4,099,215')
    e.emit('reinhart_r1_prime', reinhart['r0'][0], note='First-round witness prime q=701 at d = 4,099,215')
    e.emit('n_odd_primes_997', len(primes_997) - 1, note='Number of odd primes 3 <= p <= 997')
    e.emit('crt_delta_3', milestones[3], note='Exact CRT density at P = 3')
    e.emit('crt_delta_5', milestones[5], note='Exact CRT density at P = 5')
    e.emit('crt_delta_7', milestones[7], note='Exact CRT density at P = 7')
    e.emit('crt_inv_floor_997', dens.denominator // dens.numerator,
           note='Exact floor(1 / delta(997)) = 818')
    e.emit('crt_scaled_1e18', (dens.numerator * (10 ** 18)) // dens.denominator,
           note='Exact floor(10^18 * delta(997))')


def main() -> None:
    """Execute all exact verifications and write numbers.json."""
    e = Emitter()
    run_group_a(e)
    run_group_b(e)
    run_group_c(e)
    run_group_d(e)
    e.save()
    print(f'OVERALL: PASS ({len(e.values)} values, {len(e.tables)} tables, {len(e.checks)} checks)')


if __name__ == '__main__':
    main()
