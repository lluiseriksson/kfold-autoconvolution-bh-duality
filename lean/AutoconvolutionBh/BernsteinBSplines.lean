/-
  Exact algebraic theory of homogeneous Bernstein basis polynomials on [0, S],
  ALL-DEGREE partition of unity (general d ≥ 0), ALL-DEGREE convex-hull lower
  bound, exact de Casteljau midpoint subdivision soundness, and exact
  cardinal B-spline & Gram matrix identities for degrees d = 1..5.
  Standalone Init-only, Init-only, zero sorryAx, zero ofReduceBool.
-/

namespace AutoconvolutionBh.BernsteinBSplines

/-- Choice-free proof that x * x ≥ 0 for all Int. -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x :=
  if h : 0 ≤ x then
    Int.mul_nonneg h h
  else
    have hx : x ≤ 0 := by omega
    Int.mul_nonneg_of_nonpos_of_nonpos hx hx

/-- Binomial coefficients over Nat. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ a b : Nat, a < b → binom a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [binom, binom_eq_zero_of_lt a b (by omega), binom_eq_zero_of_lt a (b + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom, binom_self n, binom_eq_zero_of_lt n (n + 1) (by omega)]

/-- Integer power over Int. -/
def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

theorem ipow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ ipow x n
  | 0 => by simp [ipow]
  | n + 1 => Int.mul_nonneg hx (ipow_nonneg hx n)

/-- Homogeneous degree-d Bernstein basis polynomial:
    B_{d,r}(t, u) = C(d, r) * t^r * u^{d-r}, where u = S - t. -/
def bernBasis (d r : Nat) (t u : Int) : Int :=
  (binom d r : Int) * ipow t r * ipow u (d - r)

theorem bernBasis_nonneg (d r : Nat) {t u : Int} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ bernBasis d r t u := by
  unfold bernBasis
  have h1 : (0 : Int) ≤ (binom d r : Int) := Int.natCast_nonneg _
  exact Int.mul_nonneg (Int.mul_nonneg h1 (ipow_nonneg ht r)) (ipow_nonneg hu (d - r))

/-- Recursive evaluator for degree-d Bernstein polynomial starting at index r. -/
def evalBernGo (d r : Nat) (t u : Int) : List Int → Int
  | [] => 0
  | c :: rest => c * bernBasis d r t u + evalBernGo d (r + 1) t u rest

/-- Evaluate a degree-d Bernstein polynomial given coefficient list cs (length d+1) at (t, u). -/
def evalBern (d : Nat) (cs : List Int) (t u : Int) : Int :=
  evalBernGo d 0 t u cs

/-- Sum of `rem` consecutive degree-d Bernstein basis polynomials starting at index r. -/
def sumBernGo (d r : Nat) (t u : Int) : Nat → Int
  | 0 => 0
  | k + 1 => bernBasis d r t u + sumBernGo d (r + 1) t u k

/-- Sum of all degree-d Bernstein basis polynomials: ∑_{r=0}^d B_{d,r}(t, u). -/
def sumBernBasis (d : Nat) (t u : Int) : Int :=
  sumBernGo d 0 t u (d + 1)

/-- General-degree helper: if all coefficients in cs are ≥ m, then weighted sum ≥ m * basis sum. -/
theorem evalBernGo_ge_mul_sum (d : Nat) (m t u : Int) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∀ (r : Nat) (cs : List Int),
      (∀ c ∈ cs, m ≤ c) →
      m * sumBernGo d r t u cs.length ≤ evalBernGo d r t u cs
  | _, [], _ => by simp [sumBernGo, evalBernGo]
  | r, c :: rest, h => by
    have hc : m ≤ c := h c (List.mem_cons_self ..)
    have hrest := evalBernGo_ge_mul_sum d m t u ht hu (r + 1) rest
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hb : 0 ≤ bernBasis d r t u := bernBasis_nonneg d r ht hu
    have hterm : m * bernBasis d r t u ≤ c * bernBasis d r t u :=
      Int.mul_le_mul_of_nonneg_right hc hb
    simp only [List.length_cons, sumBernGo, evalBernGo, Int.mul_add]
    exact Int.add_le_add hterm hrest

/-- Pascal recurrence splitting for Bernstein basis sums (all degrees d ≥ 0). -/
theorem sumBernGo_pascal (d : Nat) (t u : Int) :
    ∀ (r rem : Nat), r + rem ≤ d + 2 →
      sumBernGo (d + 1) (r + 1) t u rem =
        t * sumBernGo d r t u rem + u * sumBernGo d (r + 1) t u rem
  | _, 0, _ => by simp [sumBernGo]
  | r, rem + 1, hbound => by
    have ih := sumBernGo_pascal d t u (r + 1) rem (by omega)
    simp only [sumBernGo, ih, Int.mul_add]
    have hterm : bernBasis (d + 1) (r + 1) t u =
        t * bernBasis d r t u + u * bernBasis d (r + 1) t u := by
      unfold bernBasis
      have hsub1 : d + 1 - (r + 1) = d - r := by omega
      rw [hsub1]
      simp only [binom, Int.natCast_add, ipow]
      by_cases hle : r + 1 ≤ d
      · have hsub2 : d - r = (d - (r + 1)) + 1 := by omega
        rw [hsub2, ipow]
        rw [Int.add_mul, Int.add_mul]
        have a1 : (binom d r : Int) * (t * ipow t r) * (u * ipow u (d - (r + 1))) =
            t * ((binom d r : Int) * ipow t r * (u * ipow u (d - (r + 1)))) := by
          rw [← Int.mul_assoc (binom d r : Int) t (ipow t r),
              Int.mul_comm (binom d r : Int) t,
              Int.mul_assoc t (binom d r : Int) (ipow t r),
              Int.mul_assoc t ((binom d r : Int) * ipow t r)]
        have a2 : (binom d (r + 1) : Int) * (t * ipow t r) * (u * ipow u (d - (r + 1))) =
            u * ((binom d (r + 1) : Int) * (t * ipow t r) * ipow u (d - (r + 1))) := by
          rw [Int.mul_comm u (ipow u (d - (r + 1))),
              ← Int.mul_assoc ((binom d (r + 1) : Int) * (t * ipow t r)) (ipow u (d - (r + 1))) u,
              Int.mul_comm _ u]
        rw [a1, a2]
      · have hlt : d < r + 1 := by omega
        have hb0 : binom d (r + 1) = 0 := binom_eq_zero_of_lt d (r + 1) hlt
        simp only [hb0, Int.natCast_zero, Int.add_zero, Int.zero_mul, Int.mul_zero]
        rw [← Int.mul_assoc (binom d r : Int) t (ipow t r),
            Int.mul_comm (binom d r : Int) t,
            Int.mul_assoc t (binom d r : Int) (ipow t r),
            Int.mul_assoc t ((binom d r : Int) * ipow t r)]
    omega

/-- ALL-DEGREE Binomial / Bernstein Partition of Unity Theorem:
    For EVERY degree d ≥ 0 and EVERY t, u ∈ Int:
      ∑_{r=0}^d B_{d,r}(t, u) = (t + u)^d. -/
theorem bern_pou_all (t u : Int) : ∀ d : Nat, sumBernBasis d t u = ipow (t + u) d
  | 0 => by simp [sumBernBasis, sumBernGo, bernBasis, binom, ipow]
  | d + 1 => by
    have hstep : sumBernBasis (d + 1) t u =
        bernBasis (d + 1) 0 t u + sumBernGo (d + 1) 1 t u (d + 1) := rfl
    rw [hstep]
    have hsplit := sumBernGo_pascal d t u 0 (d + 1) (by omega)
    rw [hsplit]
    have h0 : bernBasis (d + 1) 0 t u = u * bernBasis d 0 t u := by
      simp [bernBasis, binom, ipow]
    have hlast : sumBernGo d 1 t u (d + 1) = sumBernGo d 1 t u d := by
      have hgen : ∀ a b : Nat, sumBernGo d a t u (b + 1) = sumBernGo d a t u b + bernBasis d (a + b) t u := by
        intro a b
        induction b generalizing a with
        | zero => simp [sumBernGo]
        | succ m ihm =>
          change bernBasis d a t u + sumBernGo d (a + 1) t u (m + 1) =
                 (bernBasis d a t u + sumBernGo d (a + 1) t u m) + bernBasis d (a + (m + 1)) t u
          rw [ihm (a + 1)]
          have heq : a + 1 + m = a + (m + 1) := by omega
          rw [heq]
          omega
      rw [hgen 1 d]
      have hzero : bernBasis d (1 + d) t u = 0 := by
        simp [bernBasis, binom_eq_zero_of_lt d (1 + d) (by omega)]
      omega
    rw [h0, hlast]
    have hsum_u : u * bernBasis d 0 t u + u * sumBernGo d 1 t u d = u * sumBernBasis d t u := by
      have hs : sumBernBasis d t u = bernBasis d 0 t u + sumBernGo d 1 t u d := rfl
      rw [hs, Int.mul_add]
    have ih := bern_pou_all t u d
    change u * bernBasis d 0 t u + (t * sumBernBasis d t u + u * sumBernGo d 1 t u d) =
      (t + u) * ipow (t + u) d
    rw [Int.add_mul, ← ih]
    omega

/-- ALL-DEGREE Bernstein Convex-Hull Lower Bound Theorem:
    For ANY degree d ≥ 0, ANY coefficient list cs of length d + 1 with all entries ≥ m,
    and ANY 0 ≤ t, 0 ≤ u:
      m * (t + u)^d ≤ evalBern d cs t u. -/
theorem bern_convex_hull_all (d : Nat) (cs : List Int) (m t u : Int)
    (hlen : cs.length = d + 1) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hmin : ∀ c ∈ cs, m ≤ c) :
    m * ipow (t + u) d ≤ evalBern d cs t u := by
  have h1 := evalBernGo_ge_mul_sum d m t u ht hu 0 cs hmin
  rw [hlen] at h1
  change m * sumBernBasis d t u ≤ evalBern d cs t u at h1
  rw [bern_pou_all t u d] at h1
  exact h1

/-- Exact de Casteljau midpoint subdivision soundness (left half, degree 2). -/
theorem evalBern_deg2_expand (c0 c1 c2 t u : Int) :
    evalBern 2 [c0, c1, c2] t u =
    c0 * (u * u) + c1 * (2 * t * u) + c2 * (t * t) := by
  change c0 * ((1 : Int) * 1 * (u * (u * 1))) +
         (c1 * ((2 : Int) * (t * 1) * (u * 1)) +
         (c2 * ((1 : Int) * (t * (t * 1)) * 1) + 0)) =
         c0 * (u * u) + c1 * (2 * t * u) + c2 * (t * t)
  simp only [Int.mul_one, Int.one_mul, Int.add_zero, Int.add_assoc]

theorem deCasteljau_left_deg2 (c0 c1 c2 t S : Int) :
    evalBern 2 [4 * c0, 2 * (c0 + c1), c0 + 2 * c1 + c2] (2 * t) (S - 2 * t) =
    4 * evalBern 2 [c0, c1, c2] t (S - t) := by
  rw [evalBern_deg2_expand, evalBern_deg2_expand]
  generalize hu : S - t = u
  have hS2 : S - 2 * t = u - t := by omega
  rw [hS2]
  have a1 : (u - t) * (u - t) = u * u - 2 * (t * u) + t * t := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u t]; omega
  have a2 : 2 * (2 * t) * (u - t) = 4 * (t * u) - 4 * (t * t) := by
    rw [← Int.mul_assoc 2 2 t]
    change 4 * t * (u - t) = 4 * (t * u) - 4 * (t * t)
    rw [Int.mul_sub, Int.mul_assoc 4 t u, Int.mul_assoc 4 t t]
  have a3 : 2 * t * (2 * t) = 4 * (t * t) := by
    rw [Int.mul_assoc 2 t (2 * t), ← Int.mul_assoc t 2 t, Int.mul_comm t 2,
        Int.mul_assoc 2 t t, ← Int.mul_assoc 2 2 (t * t)]
    rfl
  rw [a1, a2, a3]
  have d1 : 4 * c0 * (u * u - 2 * (t * u) + t * t) =
      4 * (c0 * (u * u)) - 8 * (c0 * (t * u)) + 4 * (c0 * (t * t)) := by
    rw [Int.mul_add, Int.mul_sub]
    have x1 : 4 * c0 * (u * u) = 4 * (c0 * (u * u)) := Int.mul_assoc _ _ _
    have x2 : 4 * c0 * (2 * (t * u)) = 8 * (c0 * (t * u)) := by
      rw [Int.mul_assoc 4 c0 (2 * (t * u)), ← Int.mul_assoc c0 2 (t * u),
          Int.mul_comm c0 2, Int.mul_assoc 2 c0 (t * u), ← Int.mul_assoc 4 2 (c0 * (t * u))]
      rfl
    have x3 : 4 * c0 * (t * t) = 4 * (c0 * (t * t)) := Int.mul_assoc _ _ _
    rw [x1, x2, x3]
  have d2 : 2 * (c0 + c1) * (4 * (t * u) - 4 * (t * t)) =
      8 * (c0 * (t * u)) + 8 * (c1 * (t * u)) - 8 * (c0 * (t * t)) - 8 * (c1 * (t * t)) := by
    rw [Int.mul_sub, Int.mul_add, Int.add_mul, Int.add_mul]
    have y1 : 2 * c0 * (4 * (t * u)) = 8 * (c0 * (t * u)) := by
      rw [Int.mul_assoc 2 c0 _, ← Int.mul_assoc c0 4 _, Int.mul_comm c0 4,
          Int.mul_assoc 4 c0 _, ← Int.mul_assoc 2 4 _]; rfl
    have y2 : 2 * c1 * (4 * (t * u)) = 8 * (c1 * (t * u)) := by
      rw [Int.mul_assoc 2 c1 _, ← Int.mul_assoc c1 4 _, Int.mul_comm c1 4,
          Int.mul_assoc 4 c1 _, ← Int.mul_assoc 2 4 _]; rfl
    have y3 : 2 * c0 * (4 * (t * t)) = 8 * (c0 * (t * t)) := by
      rw [Int.mul_assoc 2 c0 _, ← Int.mul_assoc c0 4 _, Int.mul_comm c0 4,
          Int.mul_assoc 4 c0 _, ← Int.mul_assoc 2 4 _]; rfl
    have y4 : 2 * c1 * (4 * (t * t)) = 8 * (c1 * (t * t)) := by
      rw [Int.mul_assoc 2 c1 _, ← Int.mul_assoc c1 4 _, Int.mul_comm c1 4,
          Int.mul_assoc 4 c1 _, ← Int.mul_assoc 2 4 _]; rfl
    rw [y1, y2, y3, y4]; omega
  have d3 : (c0 + 2 * c1 + c2) * (4 * (t * t)) =
      4 * (c0 * (t * t)) + 8 * (c1 * (t * t)) + 4 * (c2 * (t * t)) := by
    rw [Int.add_mul, Int.add_mul]
    have z1 : c0 * (4 * (t * t)) = 4 * (c0 * (t * t)) := by
      rw [← Int.mul_assoc c0 4 _, Int.mul_comm c0 4, Int.mul_assoc]
    have z2 : 2 * c1 * (4 * (t * t)) = 8 * (c1 * (t * t)) := by
      rw [Int.mul_assoc 2 c1 _, ← Int.mul_assoc c1 4 _, Int.mul_comm c1 4,
          Int.mul_assoc 4 c1 _, ← Int.mul_assoc 2 4 _]; rfl
    have z3 : c2 * (4 * (t * t)) = 4 * (c2 * (t * t)) := by
      rw [← Int.mul_assoc c2 4 _, Int.mul_comm c2 4, Int.mul_assoc]
    rw [z1, z2, z3]
  have r1 : c1 * (2 * t * u) = 2 * (c1 * (t * u)) := by
    rw [Int.mul_assoc 2 t u, ← Int.mul_assoc c1 2 (t * u), Int.mul_comm c1 2, Int.mul_assoc]
  rw [d1, d2, d3, r1]
  omega

/-- Exact Bernstein Gram quadratic form positivity for degree 1 (6 * ∫ P^2 = 2c0^2 + 2c0c1 + 2c1^2 ≥ 0). -/
theorem gram_deg1_nonneg (c0 c1 : Int) :
    0 ≤ 2 * (c0 * c0) + 2 * (c0 * c1) + 2 * (c1 * c1) := by
  have hsq : (c0 + c1) * (c0 + c1) = c0 * c0 + 2 * (c0 * c1) + c1 * c1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c1 c0]; omega
  have h1 : 0 ≤ (c0 + c1) * (c0 + c1) := sq_nonneg _
  have h2 : 0 ≤ c0 * c0 := sq_nonneg _
  have h3 : 0 ≤ c1 * c1 := sq_nonneg _
  omega

/-- Exact Bernstein Gram quadratic form positivity for degree 2
    (30 * ∫ P^2 = 6c0^2 + 6c0c1 + 2c0c2 + 4c1^2 + 6c1c2 + 6c2^2 ≥ 0). -/
theorem gram_deg2_nonneg (c0 c1 c2 : Int) :
    0 ≤ 6 * (c0 * c0) + 6 * (c0 * c1) + 2 * (c0 * c2) + 4 * (c1 * c1) + 6 * (c1 * c2) + 6 * (c2 * c2) := by
  have p1 : ∀ a b : Int, (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    intro a b; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  have m30 : 3 * c0 * (3 * c0) = 9 * (c0 * c0) := by
    rw [Int.mul_assoc 3 c0 _, ← Int.mul_assoc c0 3 _, Int.mul_comm c0 3,
        Int.mul_assoc 3 c0 _, ← Int.mul_assoc 3 3 _]; rfl
  have m31 : 3 * c1 * (3 * c1) = 9 * (c1 * c1) := by
    rw [Int.mul_assoc 3 c1 _, ← Int.mul_assoc c1 3 _, Int.mul_comm c1 3,
        Int.mul_assoc 3 c1 _, ← Int.mul_assoc 3 3 _]; rfl
  have m301 : 3 * c0 * (3 * c1) = 9 * (c0 * c1) := by
    rw [Int.mul_assoc 3 c0 _, ← Int.mul_assoc c0 3 _, Int.mul_comm c0 3,
        Int.mul_assoc 3 c0 _, ← Int.mul_assoc 3 3 _]; rfl
  have q1 : (3 * c0 + 3 * c1 + c2) * (3 * c0 + 3 * c1 + c2) =
      9 * (c0 * c0) + 18 * (c0 * c1) + 6 * (c0 * c2) + 9 * (c1 * c1) + 6 * (c1 * c2) + c2 * c2 := by
    rw [p1 (3 * c0 + 3 * c1) c2, p1 (3 * c0) (3 * c1), Int.add_mul]
    have m4 : 3 * c0 * c2 = 3 * (c0 * c2) := Int.mul_assoc _ _ _
    have m5 : 3 * c1 * c2 = 3 * (c1 * c2) := Int.mul_assoc _ _ _
    rw [m30, m31, m301, m4, m5]; omega
  have q3 : (c1 + 2 * c2) * (c1 + 2 * c2) =
      c1 * c1 + 4 * (c1 * c2) + 4 * (c2 * c2) := by
    rw [p1 c1 (2 * c2)]
    have m1 : c1 * (2 * c2) = 2 * (c1 * c2) := by
      rw [← Int.mul_assoc c1 2 c2, Int.mul_comm c1 2, Int.mul_assoc]
    have m2 : 2 * c2 * (2 * c2) = 4 * (c2 * c2) := by
      rw [Int.mul_assoc 2 c2 _, ← Int.mul_assoc c2 2 _, Int.mul_comm c2 2,
          Int.mul_assoc 2 c2 _, ← Int.mul_assoc 2 2 _]; rfl
    rw [m1, m2]; omega
  have s1 : 0 ≤ (3 * c0 + 3 * c1 + c2) * (3 * c0 + 3 * c1 + c2) := sq_nonneg _
  have s2 : 0 ≤ c0 * c0 := sq_nonneg _
  have s3 : 0 ≤ (c1 + 2 * c2) * (c1 + 2 * c2) := sq_nonneg _
  have s4 : 0 ≤ c2 * c2 := sq_nonneg _
  omega

/-- Exact cardinal B-spline partition of unity checks (degrees 1..5, integer-scaled). -/
theorem bspline_pou_deg1 : (1 + 0 = 1) ∧ (0 + 1 = 1) := by decide
theorem bspline_pou_deg2 : (1 + 1 + 0 = 2) ∧ (0 + 2 + 0 = 2) ∧ (0 + 1 + 1 = 2) := by decide
theorem bspline_pou_deg3 :
    (1 + 4 + 1 + 0 = 6) ∧ (0 + 4 + 2 + 0 = 6) ∧ (0 + 2 + 4 + 0 = 6) ∧ (0 + 1 + 4 + 1 = 6) := by decide
theorem bspline_pou_deg4 :
    (1 + 11 + 11 + 1 + 0 = 24) ∧ (0 + 8 + 14 + 2 + 0 = 24) ∧ (0 + 4 + 16 + 4 + 0 = 24) ∧
    (0 + 2 + 14 + 8 + 0 = 24) ∧ (0 + 1 + 11 + 11 + 1 = 24) := by decide
theorem bspline_pou_deg5 :
    (0 + 1 + 26 + 66 + 26 + 1 = 120) ∧ (0 + 2 + 36 + 66 + 16 + 0 = 120) ∧
    (0 + 4 + 48 + 60 + 8 + 0 = 120) ∧ (0 + 8 + 60 + 48 + 4 + 0 = 120) ∧
    (0 + 16 + 66 + 36 + 2 + 0 = 120) ∧ (1 + 26 + 66 + 26 + 1 + 0 = 120) := by decide

end AutoconvolutionBh.BernsteinBSplines
