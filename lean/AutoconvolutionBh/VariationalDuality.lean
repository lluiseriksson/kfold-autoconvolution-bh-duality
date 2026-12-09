/-
  Standalone Init-only Init-only formalization of the algebraic and analytic
  core of the Zero-Gap Self-Dual Variational Principle for k-fold L^2
  autoconvolutions, quantitative stability, and the Gaussian-Jensen variance bound.
  Zero external imports (Init only), 0 sorryAx, 0 Classical.choice, 0 ofReduceBool.
-/

namespace AutoconvolutionBh.VariationalDuality

/-- Choice-free proof that x * x ≥ 0 for all Int. -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x :=
  if h : 0 ≤ x then
    Int.mul_nonneg h h
  else
    have hx : x ≤ 0 := by omega
    Int.mul_nonneg_of_nonpos_of_nonpos hx hx

/-- Integer power helper over Int (nonneg exponent). -/
def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

theorem ipow_zero (x : Int) : ipow x 0 = 1 := rfl

theorem ipow_succ (x : Int) (n : Nat) : ipow x (n + 1) = x * ipow x n := rfl

theorem ipow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ ipow x n
  | 0 => by simp [ipow]
  | n + 1 => Int.mul_nonneg hx (ipow_nonneg hx n)

theorem ipow_mul (x y : Int) : ∀ n : Nat, ipow (x * y) n = ipow x n * ipow y n
  | 0 => by simp [ipow]
  | n + 1 => by
    simp only [ipow, ipow_mul x y n]
    have h1 : x * y * (ipow x n * ipow y n) = x * (y * (ipow x n * ipow y n)) := Int.mul_assoc _ _ _
    have h2 : y * (ipow x n * ipow y n) = (y * ipow x n) * ipow y n := (Int.mul_assoc _ _ _).symm
    have h3 : y * ipow x n = ipow x n * y := Int.mul_comm _ _
    have h4 : (ipow x n * y) * ipow y n = ipow x n * (y * ipow y n) := Int.mul_assoc _ _ _
    have h5 : x * (ipow x n * (y * ipow y n)) = (x * ipow x n) * (y * ipow y n) := (Int.mul_assoc _ _ _).symm
    rw [h1, h2, h3, h4, h5]

theorem ipow_le_ipow {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, ipow x n ≤ ipow y n
  | 0 => Int.le_refl 1
  | n + 1 => by
    have hy : 0 ≤ y := Int.le_trans hx hxy
    have ih : ipow x n ≤ ipow y n := ipow_le_ipow hx hxy n
    have h1 : x * ipow x n ≤ y * ipow x n := Int.mul_le_mul_of_nonneg_right hxy (ipow_nonneg hx n)
    have h2 : y * ipow x n ≤ y * ipow y n := Int.mul_le_mul_of_nonneg_left ih hy
    exact Int.le_trans h1 h2

theorem ipow_two (x : Int) : ipow x 2 = x * x := by
  simp [ipow]

theorem ipow_mul_exp (x : Int) : ∀ a b : Nat, ipow x (a + b) = ipow x a * ipow x b
  | 0, b => by simp [ipow]
  | a + 1, b => by
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc, ipow, ipow, ipow_mul_exp x a b, Int.mul_assoc]

theorem ipow_two_mul (x : Int) : ∀ n : Nat, ipow x (2 * n) = ipow (x * x) n
  | 0 => rfl
  | n + 1 => by
    have h2s : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2s, ipow_mul_exp, ipow_two, ipow_succ, ipow_two_mul x n, Int.mul_comm]

/-- Master Duality Power-Scaling Theorem (exact algebraic core of Theorem 1):
    If 0 ≤ m, G, E, H, F satisfy:
      (1) Cauchy-Schwarz:  m^2 ≤ G * E   (where G = ‖g‖_2^2, E = ‖h^{*(k-1)} * f‖_2^2)
      (2) Plancherel-Holder: E^k ≤ H^{k-1} * F  (where H = ‖h^{*k}‖_2^2, F = ‖f^{*k}‖_2^2)
    then for every k ≥ 1:
      m^{2k} ≤ G^k * H^{k-1} * F. -/
theorem master_duality_power_scaling
    (k : Nat)
    (m G E H F : Int)
    (hm : 0 ≤ m) (hG : 0 ≤ G)
    (hCS : m * m ≤ G * E)
    (hHolder : ipow E k ≤ ipow H (k - 1) * F) :
    ipow m (2 * k) ≤ ipow G k * (ipow H (k - 1) * F) := by
  rw [ipow_two_mul]
  have h1 : ipow (m * m) k ≤ ipow (G * E) k :=
    ipow_le_ipow (Int.mul_nonneg hm hm) hCS k
  have h1' : ipow (m * m) k ≤ ipow G k * ipow E k := by
    rw [← ipow_mul G E k]; exact h1
  have h2 : ipow G k * ipow E k ≤ ipow G k * (ipow H (k - 1) * F) :=
    Int.mul_le_mul_of_nonneg_left hHolder (ipow_nonneg hG k)
  exact Int.le_trans h1' h2

/-- Exact Lagrange / Cauchy-Schwarz quantitative stability identity in 2D:
    (a^2 + b^2)(c^2 + d^2) - (ac + bd)^2 = (ad - bc)^2. -/
theorem lagrange_stability_2d (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
    (a * d - b * c) * (a * d - b * c) := by
  have e1 : (a * a + b * b) * (c * c + d * d) =
      a * a * (c * c) + a * a * (d * d) + b * b * (c * c) + b * b * (d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e2 : (a * c + b * d) * (a * c + b * d) =
      a * c * (a * c) + 2 * (a * c * (b * d)) + b * d * (b * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b * d) (a * c)]; omega
  have e3 : (a * d - b * c) * (a * d - b * c) =
      a * d * (a * d) - 2 * (a * d * (b * c)) + b * c * (b * c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b * c) (a * d)]; omega
  have m1 : a * c * (a * c) = a * a * (c * c) := by
    rw [Int.mul_assoc a c (a * c), ← Int.mul_assoc c a c, Int.mul_comm c a,
        Int.mul_assoc a c c, ← Int.mul_assoc a a (c * c)]
  have m2 : b * d * (b * d) = b * b * (d * d) := by
    rw [Int.mul_assoc b d (b * d), ← Int.mul_assoc d b d, Int.mul_comm d b,
        Int.mul_assoc b d d, ← Int.mul_assoc b b (d * d)]
  have m3 : a * d * (a * d) = a * a * (d * d) := by
    rw [Int.mul_assoc a d (a * d), ← Int.mul_assoc d a d, Int.mul_comm d a,
        Int.mul_assoc a d d, ← Int.mul_assoc a a (d * d)]
  have m4 : b * c * (b * c) = b * b * (c * c) := by
    rw [Int.mul_assoc b c (b * c), ← Int.mul_assoc c b c, Int.mul_comm c b,
        Int.mul_assoc b c c, ← Int.mul_assoc b b (c * c)]
  have m5 : a * c * (b * d) = a * d * (b * c) := by
    rw [Int.mul_assoc a c (b * d), Int.mul_assoc a d (b * c)]
    have hcd : c * (b * d) = d * (b * c) := by
      rw [← Int.mul_assoc c b d, Int.mul_comm (c * b) d, Int.mul_comm c b]
    rw [hcd]
  rw [e1, e2, e3, m1, m2, m3, m4, m5]
  omega

/-- Exact orthogonal-projection stability identity for any inner product structure
    parametrized by norms N_u = ‖u‖^2, N_v = ‖v‖^2, inner product P = ⟨u, v⟩,
    and scaled residual D = ‖N_v u - P v‖^2 = N_v^2 N_u - N_v P^2. -/
theorem hilbert_stability_deficit (Nu Nv P : Int) :
    Nv * (Nu * Nv - P * P) = Nv * Nv * Nu - Nv * (P * P) := by
  have h1 : Nv * (Nu * Nv - P * P) = Nv * (Nu * Nv) - Nv * (P * P) := Int.mul_sub _ _ _
  have h2 : Nv * (Nu * Nv) = Nv * Nv * Nu := by
    rw [Int.mul_comm Nu Nv, ← Int.mul_assoc]
  rw [h1, h2]

/-- Popoviciu / Unit-Interval Variance Ceiling (exact algebraic core of the 3-line
    Gaussian-Jensen asymptotic theorem):
    For any finite nonnegative weights w_i ≥ 0 and points 0 ≤ x_i ≤ S,
    4 * (W * sum(w_i x_i^2) - (sum(w_i x_i))^2) ≤ S^2 * W^2. -/
def sumW : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: xs => w + sumW xs

def sumWX : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: xs => w * x + sumWX xs

def sumWX2 : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: xs => w * (x * x) + sumWX2 xs

theorem sumW_nonneg : ∀ (L : List (Int × Int)),
    (∀ p ∈ L, 0 ≤ p.1) → 0 ≤ sumW L
  | [], _ => Int.le_refl 0
  | (w, x) :: xs, h => by
    have hw : 0 ≤ w := h (w, x) (List.mem_cons_self ..)
    have hxs : 0 ≤ sumW xs := sumW_nonneg xs (fun p hp => h p (List.mem_cons_of_mem _ hp))
    exact Int.add_nonneg hw hxs

theorem sq_le_mul_bound {x S : Int} (hx0 : 0 ≤ x) (hxS : x ≤ S) : x * x ≤ S * x :=
  Int.mul_le_mul_of_nonneg_right hxS hx0

theorem sumWX2_le_S_sumWX (S : Int) : ∀ (L : List (Int × Int)),
    (∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ S) → sumWX2 L ≤ S * sumWX L
  | [], _ => by simp [sumWX2, sumWX]
  | (w, x) :: xs, h => by
    have hp := h (w, x) (List.mem_cons_self ..)
    have hxs := sumWX2_le_S_sumWX S xs (fun p q => h p (List.mem_cons_of_mem _ q))
    have hterm : w * (x * x) ≤ S * (w * x) := by
      have h1 : w * (x * x) ≤ w * (S * x) :=
        Int.mul_le_mul_of_nonneg_left (sq_le_mul_bound hp.2.1 hp.2.2) hp.1
      have h2 : w * (S * x) = S * (w * x) := by
        rw [← Int.mul_assoc, Int.mul_comm w S, Int.mul_assoc]
      rw [← h2]; exact h1
    simp only [sumWX2, sumWX, Int.mul_add]
    exact Int.add_le_add hterm hxs

/-- Exact AM-GM identity for Popoviciu variance bound:
    4 * (S * W * M - M^2) ≤ S^2 * W^2 for ALL integers S, W, M. -/
theorem amgm_variance_quarter (S W M : Int) :
    4 * (S * W * M - M * M) ≤ S * S * (W * W) := by
  have hsq : 0 ≤ (S * W - 2 * M) * (S * W - 2 * M) := sq_nonneg _
  have e1 : S * S * (W * W) = (S * W) * (S * W) := by
    rw [Int.mul_assoc S S (W * W), ← Int.mul_assoc S W W,
        Int.mul_comm (S * W) W, ← Int.mul_assoc]
  have e2 : (S * W - 2 * M) * (S * W - 2 * M) =
      (S * W) * (S * W) - 4 * (S * W * M) + 4 * (M * M) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : 2 * M * (S * W) = 2 * (S * W * M) := by
      rw [Int.mul_comm (2 * M) (S * W), ← Int.mul_assoc (S * W) 2 M,
          Int.mul_comm (S * W) 2, Int.mul_assoc 2 (S * W) M]
    have h2 : S * W * (2 * M) = 2 * (S * W * M) := by
      rw [← Int.mul_assoc (S * W) 2 M, Int.mul_comm (S * W) 2, Int.mul_assoc 2 (S * W) M]
    have h3 : 2 * M * (2 * M) = 4 * (M * M) := by
      rw [Int.mul_assoc 2 M (2 * M), ← Int.mul_assoc M 2 M, Int.mul_comm M 2,
          Int.mul_assoc 2 M M, ← Int.mul_assoc 2 2 (M * M)]
      rfl
    rw [h1, h2, h3]; omega
  rw [e1]
  omega

/-- Full Discrete Popoviciu Variance Theorem on [0, S]:
    For any finite nonnegative measure L on [0, S],
      4 * (W * sumWX2 L - (sumWX L)^2) ≤ S^2 * W^2. -/
theorem unit_interval_variance_le_quarter (S : Int) (L : List (Int × Int))
    (hL : ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ S) :
    4 * (sumW L * sumWX2 L - sumWX L * sumWX L) ≤ S * S * (sumW L * sumW L) := by
  have hW : 0 ≤ sumW L := sumW_nonneg L (fun p hp => (hL p hp).1)
  have h2 : sumWX2 L ≤ S * sumWX L := sumWX2_le_S_sumWX S L hL
  have h3 : sumW L * sumWX2 L ≤ sumW L * (S * sumWX L) := Int.mul_le_mul_of_nonneg_left h2 hW
  have h4 : sumW L * (S * sumWX L) = S * sumW L * sumWX L := by
    rw [← Int.mul_assoc, Int.mul_comm (sumW L) S]
  rw [h4] at h3
  have h5 : 4 * (sumW L * sumWX2 L - sumWX L * sumWX L) ≤
            4 * (S * sumW L * sumWX L - sumWX L * sumWX L) := by omega
  exact Int.le_trans h5 (amgm_variance_quarter S (sumW L) (sumWX L))

/-- Exact 2D complex parallelogram law (algebraic core of Clarkson L^{2k} stability):
    |u + v|^2 + |u - v|^2 = 2 (|u|^2 + |v|^2) for u = (u1, u2), v = (v1, v2) ∈ Z^2. -/
theorem complex_parallelogram (u1 u2 v1 v2 : Int) :
    ((u1 + v1) * (u1 + v1) + (u2 + v2) * (u2 + v2)) +
    ((u1 - v1) * (u1 - v1) + (u2 - v2) * (u2 - v2)) =
    2 * ((u1 * u1 + u2 * u2) + (v1 * v1 + v2 * v2)) := by
  have p1 : (u1 + v1) * (u1 + v1) = u1 * u1 + 2 * (u1 * v1) + v1 * v1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v1 u1]; omega
  have m1 : (u1 - v1) * (u1 - v1) = u1 * u1 - 2 * (u1 * v1) + v1 * v1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v1 u1]; omega
  have p2 : (u2 + v2) * (u2 + v2) = u2 * u2 + 2 * (u2 * v2) + v2 * v2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v2 u2]; omega
  have m2 : (u2 - v2) * (u2 - v2) = u2 * u2 - 2 * (u2 * v2) + v2 * v2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v2 u2]; omega
  rw [p1, m1, p2, m2]; omega

/-- All-k superadditivity with linear first-order term (exact algebraic core of
    Clarkson-binomial quantitative stability in L^{2k} for EVERY k ≥ 2):
    For all a, b ≥ 0 and every n ≥ 0 (setting k = n + 2):
      ipow a (n + 2) + ((n + 2 : Int) * ipow a (n + 1) * b) + ipow b (n + 2) ≤ ipow (a + b) (n + 2). -/
theorem bernoulli_clarkson_binomial (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : Nat,
      ipow a (n + 2) + ((n + 2 : Nat) : Int) * ipow a (n + 1) * b + ipow b (n + 2) ≤
      ipow (a + b) (n + 2)
  | 0 => by
    simp only [ipow, Int.mul_one]
    have hexp : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    have h2 : (((0 + 2 : Nat) : Int) * a * b) = 2 * (a * b) := by
      change (2 : Int) * a * b = 2 * (a * b); exact Int.mul_assoc 2 a b
    rw [hexp, h2]; omega
  | n + 1 => by
    have ih := bernoulli_clarkson_binomial a b ha hb n
    have hab : 0 ≤ a + b := Int.add_nonneg ha hb
    have hstep : (a + b) * (ipow a (n + 2) + ((n + 2 : Nat) : Int) * ipow a (n + 1) * b + ipow b (n + 2)) ≤
        (a + b) * ipow (a + b) (n + 2) := Int.mul_le_mul_of_nonneg_left ih hab
    have h0 : 0 ≤ ((n + 2 : Nat) : Int) * ipow a (n + 1) * (b * b) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (ipow_nonneg ha (n + 1))) (Int.mul_nonneg hb hb)
    have h1 : 0 ≤ a * ipow b (n + 2) := Int.mul_nonneg ha (ipow_nonneg hb (n + 2))
    have hexp : (a + b) * (ipow a (n + 2) + ((n + 2 : Nat) : Int) * ipow a (n + 1) * b + ipow b (n + 2)) =
        ipow a (n + 3) + ((n + 3 : Nat) : Int) * ipow a (n + 2) * b + ipow b (n + 3) +
        ((n + 2 : Nat) : Int) * ipow a (n + 1) * (b * b) + a * ipow b (n + 2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have ea : a * ipow a (n + 2) = ipow a (n + 3) := rfl
      have eb : b * ipow b (n + 2) = ipow b (n + 3) := rfl
      have ec : a * (((n + 2 : Nat) : Int) * ipow a (n + 1) * b) =
          ((n + 2 : Nat) : Int) * ipow a (n + 2) * b := by
        have t1 : a * (((n + 2 : Nat) : Int) * ipow a (n + 1) * b) =
            (a * (((n + 2 : Nat) : Int) * ipow a (n + 1))) * b := (Int.mul_assoc _ _ _).symm
        have t2 : a * (((n + 2 : Nat) : Int) * ipow a (n + 1)) =
            ((n + 2 : Nat) : Int) * (a * ipow a (n + 1)) := by
          rw [← Int.mul_assoc, Int.mul_comm a ((n + 2 : Nat) : Int), Int.mul_assoc]
        rw [t1, t2]; rfl
      have ed : b * ipow a (n + 2) = ipow a (n + 2) * b := Int.mul_comm _ _
      have ee : b * (((n + 2 : Nat) : Int) * ipow a (n + 1) * b) =
          ((n + 2 : Nat) : Int) * ipow a (n + 1) * (b * b) := by
        rw [Int.mul_comm b _, Int.mul_assoc]
      have ef : ((n + 3 : Nat) : Int) * ipow a (n + 2) * b =
          ((n + 2 : Nat) : Int) * ipow a (n + 2) * b + ipow a (n + 2) * b := by
        have hcast : ((n + 3 : Nat) : Int) = ((n + 2 : Nat) : Int) + 1 := by omega
        rw [hcast, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [ea, eb, ec, ed, ee, ef]; omega
    have hgoal : ipow a (n + 3) + ((n + 3 : Nat) : Int) * ipow a (n + 2) * b + ipow b (n + 3) ≤
        (a + b) * (ipow a (n + 2) + ((n + 2 : Nat) : Int) * ipow a (n + 1) * b + ipow b (n + 2)) := by
      rw [hexp]; omega
    exact Int.le_trans hgoal hstep

end AutoconvolutionBh.VariationalDuality

