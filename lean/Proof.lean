import Mathlib

/-!
# The survival step of the five-index calibration lower bound

This file proves the local inequalities and the potential estimate for every positive depth.

Conventions. Indices `i` are numbered 1 through 5. A local history is a child index `i` together
with the sign `s` of entry `i` of that node's vector (`true` is positive); the sign is
irrelevant at `i = 1` (entry 0) and `i = 5` (no later entries). A path from the root lists
these pairs node by node; a time word of the family gives a path of length `d` whose index
counts are the multiplicities `h (1, 3, 9, 27, 216)`. A node's state is the pair `(D₊, D₋)`.
-/

noncomputable section

namespace CalibrationStep

/-- `X = 2R/(1+2R)`: chance that the next sign is positive after a positive sign. -/
def X (R : ℝ) : ℝ := 2 * R / (1 + 2 * R)

/-- `Y = R/(2+R)`: chance that the next sign is positive after a negative sign. -/
def Y (R : ℝ) : ℝ := R / (2 + R)

/-- `V = 2/(2+R) = 1 - Y`: chance that the next sign is negative after a negative sign. -/
def V (R : ℝ) : ℝ := 2 / (2 + R)

/-- The unrounded tilt `R_* = 2^(6(v - 1/2))`. -/
def tiltStar (v : ℝ) : ℝ := (2 : ℝ) ^ (6 * (v - 1 / 2))

/-- `P`: `1/2` at `i = 1` (the first sign is fair), `X` at a positive entry, `Y` at a negative one. -/
def P (i : ℕ) (s : Bool) (R : ℝ) : ℝ :=
  if i = 1 then 1 / 2 else if s then X R else Y R

/-- `a = P X^(4-i)`: all later entries of the local vector exceed entry `i`; `a = 1` at `i = 5`. -/
def a (i : ℕ) (s : Bool) (R : ℝ) : ℝ :=
  if i = 5 then 1 else P i s R * X R ^ (4 - i)

/-- `b = (1-P) V^(4-i)`: all later entries are smaller than entry `i`; `b = 1` at `i = 5`. -/
def b (i : ℕ) (s : Bool) (R : ℝ) : ℝ :=
  if i = 5 then 1 else (1 - P i s R) * V R ^ (4 - i)

/-- Reference factors `(g₁,…,g₅) = (4/27, 4√2/27, 2√2/9, √2/3, 1)`. -/
def g : ℕ → ℝ
  | 1 => 4 / 27
  | 2 => 4 * Real.sqrt 2 / 27
  | 3 => 2 * Real.sqrt 2 / 9
  | 4 => Real.sqrt 2 / 3
  | 5 => 1
  | _ => 1

/-- `v = D°₊ / ‖D°‖₁` when `‖D°‖₁ > 0`, else `1/2`, where `D° = (max(D₊,0), max(D₋,0))`. -/
def weight (D : ℝ × ℝ) : ℝ :=
  if 0 < max D.1 0 + max D.2 0 then max D.1 0 / (max D.1 0 + max D.2 0) else 1 / 2

/-- The rounded tilt `R = ⌊8d · 2^(6(v-1/2))⌋ / (8d)`. -/
def tilt (d : ℕ) (v : ℝ) : ℝ :=
  ((⌊8 * (d : ℝ) * tiltStar v⌋ : ℤ) : ℝ) / (8 * (d : ℝ))

/-- A rounded increment `⌈d log₂(gᵢ/p)⌉ / d`. -/
def incr (d : ℕ) (gi p : ℝ) : ℝ :=
  ((⌈(d : ℝ) * Real.logb 2 (gi / p)⌉ : ℤ) : ℝ) / (d : ℝ)

/-- The child state after entry `i` with sign `s`, at a node with state `D`:
`D'₊ = D₊ + ⌈d log₂(gᵢ/a)⌉/d`, `D'₋ = D₋ + ⌈d log₂(gᵢ/b)⌉/d`, with `a, b` at the node's tilt. -/
def step (d : ℕ) (D : ℝ × ℝ) (i : ℕ) (s : Bool) : ℝ × ℝ :=
  (D.1 + incr d (g i) (a i s (tilt d (weight D))),
   D.2 + incr d (g i) (b i s (tilt d (weight D))))

/-- The state reached from state `D` along a path. -/
def walk (d : ℕ) : ℝ × ℝ → List (ℕ × Bool) → ℝ × ℝ
  | D, [] => D
  | D, e :: rest => walk d (step d D e.1 e.2) rest

/-- The two products `(∏ a, ∏ b)` of local survival probabilities along a path from state `D`,
each factor at the tilt of its own node. -/
def survival (d : ℕ) : ℝ × ℝ → List (ℕ × Bool) → ℝ × ℝ
  | _, [] => (1, 1)
  | D, e :: rest =>
    (a e.1 e.2 (tilt d (weight D)) * (survival d (step d D e.1 e.2) rest).1,
     b e.1 e.2 (tilt d (weight D)) * (survival d (step d D e.1 e.2) rest).2)

/-- The potential `L(D) = ‖D°‖₂²`. -/
def L (D : ℝ × ℝ) : ℝ := max D.1 0 ^ 2 + max D.2 0 ^ 2

/-- Multiplicities `(c₁,…,c₅) = h (1, 3, 9, 27, 216)`. -/
def mult (h : ℕ) : ℕ → ℕ
  | 1 => h
  | 2 => 3 * h
  | 3 => 9 * h
  | 4 => 27 * h
  | 5 => 216 * h
  | _ => 0

/-- `ε_h = 2^(-34√d) ∏ᵢ gᵢ^cᵢ` with `d = 256 h`. -/
def eps (h : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(34 * Real.sqrt ((256 * h : ℕ) : ℝ))) * ∏ i ∈ Finset.Icc 1 5, g i ^ mult h i

/-- A tangent bound for the common normalizer of the two transition kernels. -/
private lemma log_normalizer (t : ℝ) :
    Real.log (1 + 2 * Real.exp t) ≤ Real.log 3 + (2 / 3) * t + t ^ 2 / 8 := by
  let F := fun x : ℝ => (2 / 3) * x + x ^ 2 / 8 - Real.log (1 + 2 * Real.exp x)
  let G := fun x : ℝ => 2 / 3 + x / 4 - 2 * Real.exp x / (1 + 2 * Real.exp x)
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    have h := (Real.hasDerivAt_exp x).const_mul 2
    have hlog := (h.const_add 1).log (by positivity)
    convert (((hasDerivAt_id x).const_mul (2 / 3)).add
      (((hasDerivAt_id x).pow 2).div_const 8)).sub hlog using 1
    · funext y; rfl
    · dsimp [G]; ring
  have hG (x : ℝ) : HasDerivAt G
      (1 / 4 - 2 * Real.exp x / (1 + 2 * Real.exp x) ^ 2) x := by
    have h := (Real.hasDerivAt_exp x).const_mul 2
    convert (((hasDerivAt_id x).div_const 4).const_add (2 / 3)).sub
      (h.div (h.const_add 1) (by positivity)) using 1
    · funext y; rfl
    · field_simp
      ring
  have mono : Monotone G := monotone_of_deriv_nonneg (fun x => (hG x).differentiableAt)
    (fun x => by
      rw [(hG x).deriv, sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - 2 * Real.exp x)])
  have hz : G 0 = 0 := by norm_num [G]
  have hmin : F 0 ≤ F t := by
    rcases le_total 0 t with ht | ht
    · apply monotoneOn_of_deriv_nonneg (D := Set.Ici 0) (convex_Ici 0)
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
        (fun x _ => (hF x).differentiableAt.differentiableWithinAt) _ Set.self_mem_Ici ht ht
      intro x hx
      rw [(hF x).deriv, ← hz]
      exact mono (interior_subset (s := Set.Ici 0) hx)
    · apply antitoneOn_of_deriv_nonpos (D := Set.Iic 0) (convex_Iic 0)
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
        (fun x _ => (hF x).differentiableAt.differentiableWithinAt) _ ht Set.self_mem_Iic ht
      intro x hx
      rw [(hF x).deriv, ← hz]
      exact mono (interior_subset (s := Set.Iic 0) hx)
  norm_num [F] at hmin
  linarith

private lemma tiltStar_exp (v : ℝ) :
    tiltStar v = Real.exp (6 * Real.log 2 * (v - 1 / 2)) := by
  rw [tiltStar, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private lemma log_transitions (t : ℝ) :
    Real.log (X (Real.exp t)) = Real.log 2 + t - Real.log (1 + 2 * Real.exp t) ∧
    Real.log (1 - X (Real.exp t)) = -Real.log (1 + 2 * Real.exp t) := by
  have h : 1 - X (Real.exp t) = 1 / (1 + 2 * Real.exp t) := by
    unfold X
    field_simp
    ring
  rw [h, X, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_exp,
    Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub]
  exact ⟨rfl, rfl⟩

private lemma transition_symmetry (t : ℝ) :
    Y (Real.exp t) = 1 - X (Real.exp (-t)) ∧
    V (Real.exp t) = X (Real.exp (-t)) := by
  rw [Real.exp_neg]
  unfold Y V X
  constructor <;> field_simp <;> ring

private lemma transition_range {r : ℝ} (hr : 0 < r) :
    0 < X r ∧ X r < 1 ∧ 0 < Y r ∧ Y r < 1 ∧ 0 < V r := by
  unfold X Y V
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith),
    by positivity, (div_lt_one (by positivity)).2 (by linarith), by positivity⟩

private lemma log_to_product {c p q v : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q)
    (h : Real.log c ≤ v * Real.log p + (1-v) * Real.log q) :
    c ≤ p ^ v * q ^ (1-v) := by
  apply (Real.log_le_log_iff hc (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _))).1
  rwa [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hq _).ne',
    Real.log_rpow hp, Real.log_rpow hq]

/-- Inequality (1), at the unrounded tilt, for every weight `v ∈ [0, 1]` including the endpoints:
`P^v (1-P)^(1-v) ≥ √2/3` for `P = X` and for `P = Y`, and `X^v V^(1-v) ≥ 2/3`. -/
theorem one_coordinate (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.sqrt 2 / 3 ≤ X (tiltStar v) ^ v * (1 - X (tiltStar v)) ^ (1 - v) ∧
    Real.sqrt 2 / 3 ≤ Y (tiltStar v) ^ v * (1 - Y (tiltStar v)) ^ (1 - v) ∧
    2 / 3 ≤ X (tiltStar v) ^ v * V (tiltStar v) ^ (1 - v) := by
  let k := 6 * Real.log 2
  let w := v - 1 / 2
  let t := k * w
  have ht : tiltStar v = Real.exp t := tiltStar_exp v
  obtain ⟨hx, hx', hy, hy', hV⟩ := transition_range (Real.exp_pos t)
  have hlog := Real.log_two_lt_d9
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h8 : 0 ≤ k * (1 - k / 8) * w^2 :=
    mul_nonneg (mul_nonneg hk (by dsimp [k]; linarith)) (sq_nonneg _)
  have h16 : 0 ≤ k * (2/3 - k / 8) * w^2 :=
    mul_nonneg (mul_nonneg hk (by dsimp [k]; linarith)) (sq_nonneg _)
  have hw : v = w + 1 / 2 := by dsimp [w]; ring
  have hroot : Real.log (Real.sqrt 2 / 3) = Real.log 2 / 2 - Real.log 3 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by norm_num)]
  obtain ⟨hX, hU⟩ := log_transitions t
  obtain ⟨hX', hU'⟩ := log_transitions (-t)
  obtain ⟨hY, hV'⟩ := transition_symmetry t
  have hC : 1 - Y (Real.exp t) = X (Real.exp (-t)) := by rw [hY]; ring
  have hp := log_normalizer t
  have hm := log_normalizer (-t)
  rw [ht]
  refine ⟨log_to_product (by positivity) hx (sub_pos.mpr hx') ?_,
    log_to_product (by positivity) hy (sub_pos.mpr hy') ?_,
    log_to_product (by norm_num) hx hV ?_⟩
  · rw [hroot, hX, hU]
    rw [hw]
    dsimp [t, k] at hp h8 ⊢
    linarith only [hp, h8]
  · rw [hroot, hC, hY, hU', hX', hw]
    dsimp [t, k] at hm h8 ⊢
    linarith only [hm, h8]
  · rw [Real.log_div (by norm_num) (by norm_num), hX, hV', hX']
    have hpos := mul_le_mul_of_nonneg_left hp hv0
    have hneg := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hv1)
    rw [hw] at hpos hneg ⊢
    dsimp [t, k] at hpos hneg h16 ⊢
    linarith only [hpos, hneg, h16]

private lemma P_range (i : ℕ) (s : Bool) {r : ℝ} (hr : 0 < r) :
    0 < P i s r ∧ P i s r < 1 := by
  obtain ⟨hx, hx', hy, hy', _⟩ := transition_range hr
  unfold P
  split
  · constructor <;> norm_num
  · cases s <;> simp_all

private lemma weighted_factors {p q x y v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (p*x^n)^v * (q*y^n)^(1-v) = (p^v*q^(1-v)) * (x^v*y^(1-v))^n := by
  rw [Real.mul_rpow hp (pow_nonneg hx _), Real.mul_rpow hq (pow_nonneg hy _),
    ← Real.rpow_pow_comm hx, ← Real.rpow_pow_comm hy, mul_pow]
  ring

/-- Local survival: `a^v b^(1-v) ≥ gᵢ` in every local history at the unrounded tilt. -/
theorem local_survival (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (i : ℕ) (hi1 : 1 ≤ i) (hi5 : i ≤ 5)
    (s : Bool) :
    g i ≤ a i s (tiltStar v) ^ v * b i s (tiltStar v) ^ (1 - v) := by
  let r := tiltStar v
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨hx, _, _, _, hy⟩ := transition_range hr
  obtain ⟨hp, hp'⟩ := P_range i s hr
  obtain ⟨hX, hY, hXV⟩ := one_coordinate v hv0 hv1
  change _ ≤ X r ^ v * V r ^ (1-v) at hXV
  by_cases hi : i = 5
  · subst i; norm_num [g, a, b]
  rw [a, b, ite_eq_right hi, ite_eq_right hi, weighted_factors hp.le (sub_nonneg.mpr hp'.le) hx.le hy.le]
  change _ ≤ (P i s r ^ v * (1-P i s r)^(1-v)) * (X r ^ v * V r ^ (1-v))^(4-i)
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2/3) hXV (4-i)
  by_cases hi' : i = 1
  · subst i
    have hf : (1/2 : ℝ)^v * (1/2 : ℝ)^(1-v) = 1/2 := by
      rw [← Real.rpow_add (by norm_num), show v + (1-v) = 1 by ring, Real.rpow_one]
    norm_num [P, g, hf] at hpow ⊢
    linarith
  · have hP : Real.sqrt 2 / 3 ≤ P i s r ^ v * (1 - P i s r) ^ (1-v) := by
      cases s <;> simp only [P, ite_eq_right hi', Bool.false_eq_true, ↓reduceIte]
      · exact hY
      · exact hX
    refine le_trans ?_ (mul_le_mul hP hpow (by positivity) (by positivity))
    interval_cases i <;> norm_num [g] <;> ring_nf <;> simp_all

private lemma weight_bounds (D : ℝ × ℝ) : 0 ≤ weight D ∧ weight D ≤ 1 := by
  unfold weight
  split_ifs with h
  · exact ⟨div_nonneg (le_max_right ..) h.le,
      (div_le_one h).2 (le_add_of_nonneg_right (le_max_right ..))⟩
  · constructor <;> norm_num

private lemma rounded_tilt_bounds (d : ℕ) (hd : 1 ≤ d) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1/8 ≤ tilt d v ∧ tilt d v ≤ tiltStar v ∧ tiltStar v ≤ 8 ∧
    tiltStar v ≤ (1 + 1 / (d : ℝ)) * tilt d v := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsₗ : (1/8 : ℝ) ≤ tiltStar v := by
    calc
      _ = (2 : ℝ)^(-3 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsu : tiltStar v ≤ 8 := by
    calc
      _ ≤ (2 : ℝ)^(3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num
  have hz : (d : ℤ) ≤ ⌊8 * (d : ℝ) * tiltStar v⌋ := Int.le_floor.mpr (by
    push_cast
    nlinarith [mul_nonneg hd'.le (sub_nonneg.mpr hsₗ)])
  have hr : 1/8 ≤ tilt d v := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 8*d)).2
    have hz' : (d : ℝ) ≤ (⌊8 * (d : ℝ) * tiltStar v⌋ : ℤ) := by exact_mod_cast hz
    linarith
  have he : tilt d v * (8*d) = (⌊8*(d:ℝ)*tiltStar v⌋ : ℤ) :=
    div_mul_cancel₀ _ (by positivity)
  have hf := Int.floor_le (8 * (d : ℝ) * tiltStar v)
  have hl := Int.lt_floor_add_one (8 * (d : ℝ) * tiltStar v)
  refine ⟨hr, (div_le_iff₀ (by positivity : (0:ℝ) < 8*d)).2 (by linarith), hsu, ?_⟩
  field_simp
  nlinarith

private lemma complements {r : ℝ} (hr : 0 < r) :
    1 - X r = 1/(1+2*r) ∧ 1 - Y r = V r := by
  unfold X Y V
  constructor <;> field_simp <;> ring

private lemma reference_range {i : ℕ} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) :
    (1/131072 : ℝ) ≤ g i ∧ g i ≤ 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h0 := Real.sqrt_nonneg 2
  have h1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith
  interval_cases i <;> norm_num [g] <;> constructor <;> linarith

private lemma factor_range {p x : ℝ} {n : ℕ} (hn : n ≤ 3)
    (hp : p ∈ Set.Icc (1/17 : ℝ) 1) (hx : x ∈ Set.Icc (1/17 : ℝ) 1) :
    p * x^n ∈ Set.Icc (1/131072 : ℝ) 1 := by
  have h₁ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/17) (by norm_num) hn
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/17) hx.1 n
  have h₃ := mul_le_mul hp.1 (h₁.trans h₂) (by norm_num) (by linarith [hp.1] : 0 ≤ p)
  refine ⟨(by norm_num : (1/131072 : ℝ) ≤ (1/17)*(1/17)^3) |>.trans h₃, ?_⟩
  simpa only [one_mul] using mul_le_mul hp.2 (pow_le_one₀ (n := n) (by linarith [hx.1]) hx.2)
    (pow_nonneg (by linarith [hx.1]) _) zero_le_one

private lemma local_range {r : ℝ} (hl : 1/8 ≤ r) (hu : r ≤ 8) (i : ℕ) (hi : 1 ≤ i) (s : Bool) :
    a i s r ∈ Set.Icc (1/131072 : ℝ) 1 ∧ b i s r ∈ Set.Icc (1/131072 : ℝ) 1 := by
  have hr : 0 < r := by linarith
  obtain ⟨huX, huY⟩ := complements hr
  have hx : X r ∈ Set.Icc (1/17 : ℝ) 1 := by
    exact ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (transition_range hr).2.1.le⟩
  have hy : Y r ∈ Set.Icc (1/17 : ℝ) 1 := by
    exact ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (transition_range hr).2.2.2.1.le⟩
  have hV : V r ∈ Set.Icc (1/17 : ℝ) 1 := by
    exact ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (div_le_one (by positivity)).2 (by linarith)⟩
  have hU : 1 - X r ∈ Set.Icc (1/17 : ℝ) 1 := by
    rw [huX]
    exact ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (div_le_one (by positivity)).2 (by linarith)⟩
  have hP : P i s r ∈ Set.Icc (1/17 : ℝ) 1 ∧ 1 - P i s r ∈ Set.Icc (1/17 : ℝ) 1 := by
    unfold P
    split
    · norm_num [Set.mem_Icc]
    · cases s <;> simp_all
  by_cases h : i = 5
  · simp [a, b, h, Set.mem_Icc]; norm_num
  · exact ⟨by simpa [a, h] using factor_range (by omega : 4-i ≤ 3) hP.1 hx,
           by simpa [b, h] using factor_range (by omega : 4-i ≤ 3) hP.2 hV⟩

/-- Moving the tilt upwards from r to u increases each elementary factor by at most c. -/
private lemma factor_compare {r u c : ℝ} (hr : 0 < r) (hru : r ≤ u) (hc : 1 ≤ c)
    (hur : u ≤ c*r) (i : ℕ) (s : Bool) :
    P i s u ≤ c * P i s r ∧ 1-P i s u ≤ c*(1-P i s r) ∧
    X u ≤ c*X r ∧ V u ≤ c*V r := by
  have hu := hr.trans_le hru
  have hscale {m n M N : ℝ} (hm : 0 ≤ M) (hn : 0 < n) (hN : n ≤ N) (hM : M ≤ c*m) :
      M/N ≤ c * (m/n) := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_left hm hn hN).trans (div_le_div_of_nonneg_right hM hn.le)
  have hx : X u ≤ c*X r := hscale (by positivity) (by positivity) (by linarith) (by linarith)
  have hy : Y u ≤ c*Y r := hscale hu.le (by positivity) (by linarith) hur
  have hV : V u ≤ c*V r := hscale (by norm_num) (by positivity) (by linarith) (by linarith)
  have hU : 1-X u ≤ c*(1-X r) := by
    rw [(complements hu).1, (complements hr).1]
    exact hscale (by norm_num) (by positivity) (by linarith) (by linarith)
  refine ⟨?_, ?_, hx, hV⟩ <;> unfold P <;> split
  · linarith
  · cases s <;> assumption
  · linarith
  · cases s
    · simpa only [Bool.false_eq_true, ↓reduceIte, (complements hu).2, (complements hr).2] using hV
    · exact hU

private lemma product_compare {p q x y c : ℝ} (hc : 1 ≤ c) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : p ≤ c*q) (h₂ : x ≤ c*y) {n : ℕ} (hn : n ≤ 3) :
    p*x^n ≤ c^4 * (q*y^n) := by
  calc
    _ ≤ (c*q)*(c*y)^n := mul_le_mul h₁ (pow_le_pow_left₀ hx h₂ _) (pow_nonneg hx _) (by positivity)
    _ = c^(n+1) * (q*y^n) := by rw [mul_pow, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) (by positivity)

private lemma local_compare {r u c : ℝ} (hr : 0 < r) (hru : r ≤ u) (hc : 1 ≤ c)
    (hur : u ≤ c*r) (i : ℕ) (hi : 1 ≤ i) (s : Bool) :
    a i s u ≤ c^4 * a i s r ∧ b i s u ≤ c^4 * b i s r := by
  obtain ⟨hp, hq, hx, hy⟩ := factor_compare hr hru hc hur i s
  have hu := hr.trans_le hru
  obtain ⟨hq₁, hq₂⟩ := P_range i s hr
  have ht := transition_range hu
  have ht' := transition_range hr
  by_cases h : i = 5
  · simpa [a, b, h] using (one_le_pow₀ hc (n := 4))
  · simp only [a, b, ite_eq_right h]
    exact ⟨product_compare hc hq₁.le ht.1.le ht'.1.le hp hx (by omega),
           product_compare hc (sub_nonneg.mpr hq₂.le)
             ht.2.2.2.2.le ht'.2.2.2.2.le hq hy (by omega)⟩

private lemma incr_bounds (d : ℕ) (hd : 1 ≤ d) (g p : ℝ) :
    Real.logb 2 (g/p) ≤ incr d g p ∧ incr d g p ≤ Real.logb 2 (g/p) + 1/d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨(le_div_iff₀ hd').2 ?_, (div_le_iff₀ hd').2 ?_⟩
  · linarith [Int.le_ceil ((d : ℝ) * Real.logb 2 (g/p))]
  · rw [add_mul, div_mul_cancel₀ _ hd'.ne']
    linarith [Int.ceil_lt_add_one ((d : ℝ) * Real.logb 2 (g/p))]

private lemma abs_incr (d : ℕ) (hd : 1 ≤ d) {g p : ℝ}
    (hg : g ∈ Set.Icc (1/131072 : ℝ) 1) (hp : p ∈ Set.Icc (1/131072 : ℝ) 1) :
    |incr d g p| ≤ 18 := by
  have h₁ : 0 < g := by linarith [hg.1]
  have h₂ : 0 < p := by linarith [hp.1]
  have hq := div_pos h₁ h₂
  have hl : -17 ≤ Real.logb 2 (g/p) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hq).2
    norm_num
    apply (le_div_iff₀ h₂).2
    linarith [hp.2, hg.1]
  have hu : Real.logb 2 (g/p) ≤ 17 := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hq).2
    norm_num
    apply (div_le_iff₀ h₂).2
    linarith [hg.2, hp.1]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdiv : 1/(d:ℝ) ≤ 1 := (div_le_one (by linarith)).2 hd'
  obtain ⟨hlo, hhi⟩ := incr_bounds d hd g p
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma log_loss {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (h : x ≤ (1+1/d)^4 * y) : Real.log x ≤ 4/d + Real.log y := by
  have hc : 0 < 1+1/d := by positivity
  have H := Real.log_le_log hx h
  rw [Real.log_mul (pow_pos hc _).ne' hy.ne', Real.log_pow] at H
  have hl := Real.log_le_sub_one_of_pos hc
  norm_num only [Nat.cast_ofNat] at H
  simp only [div_eq_mul_inv] at hl H ⊢
  linarith

/-- Inequality (2) and the increment bound: for every `d ≥ 1`, every state and every local
history, the actual update `δ = D' - D` obeys `v δ₊ + (1-v) δ₋ ≤ (4/ln 2 + 1)/d < 7/d`
and `|δ₊|, |δ₋| ≤ 18`. -/
theorem step_bound (d : ℕ) (hd : 1 ≤ d) (D : ℝ × ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi5 : i ≤ 5)
    (s : Bool) :
    weight D * ((step d D i s).1 - D.1) + (1 - weight D) * ((step d D i s).2 - D.2)
        ≤ (4 / Real.log 2 + 1) / d ∧
      (4 / Real.log 2 + 1) / d < 7 / d ∧
      |(step d D i s).1 - D.1| ≤ 18 ∧ |(step d D i s).2 - D.2| ≤ 18 := by
  let v := weight D
  let r := tilt d v
  let u := tiltStar v
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨hv, hv'⟩ := weight_bounds D
  change 0 ≤ v at hv
  change v ≤ 1 at hv'
  obtain ⟨hrₗ, hru, hu₈, hur⟩ := rounded_tilt_bounds d hd v hv hv'
  change 1/8 ≤ r at hrₗ
  change r ≤ u at hru
  change u ≤ 8 at hu₈
  have hg := reference_range hi1 hi5
  have hg₀ : 0 < g i := by linarith [hg.1]
  obtain ⟨ha, hb⟩ := local_range hrₗ (hru.trans hu₈) i hi1 s
  obtain ⟨ha', hb'⟩ := local_range (hrₗ.trans hru) hu₈ i hi1 s
  have ha₀ : 0 < a i s r := by linarith [ha.1]
  have hb₀ : 0 < b i s r := by linarith [hb.1]
  have ha₁ : 0 < a i s u := by linarith [ha'.1]
  have hb₁ : 0 < b i s u := by linarith [hb'.1]
  have hc : 1 ≤ 1 + 1/(d:ℝ) := by linarith [one_div_pos.mpr hd']
  obtain ⟨hac, hbc⟩ := local_compare (by linarith : 0 < r) hru hc hur i hi1 s
  have hA := mul_le_mul_of_nonneg_left (log_loss ha₁ ha₀ hd' hac) hv
  have hB := mul_le_mul_of_nonneg_left (log_loss hb₁ hb₀ hd' hbc) (sub_nonneg.mpr hv')
  have hs := Real.log_le_log hg₀ (local_survival v hv hv' i hi1 hi5 s)
  change Real.log _ ≤ Real.log (a i s u ^ v * b i s u ^ (1-v)) at hs
  rw [Real.log_mul (Real.rpow_pos_of_pos ha₁ _).ne' (Real.rpow_pos_of_pos hb₁ _).ne',
    Real.log_rpow ha₁, Real.log_rpow hb₁] at hs
  have hlog : v * Real.log (g i / a i s r) + (1-v)*Real.log (g i / b i s r) ≤ 4/d := by
    rw [Real.log_div hg₀.ne' ha₀.ne', Real.log_div hg₀.ne' hb₀.ne']
    linarith only [hs, hA, hB]
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquot := div_le_div_of_nonneg_right hlog h₂.le
  have h₁ := mul_le_mul_of_nonneg_left (incr_bounds d hd (g i) (a i s r)).2 hv
  have h₃ := mul_le_mul_of_nonneg_left (incr_bounds d hd (g i) (b i s r)).2 (sub_nonneg.mpr hv')
  simp only [step, add_sub_cancel_left]
  change v * incr d (g i) (a i s r) + (1-v) * incr d (g i) (b i s r) ≤ _ ∧ _
  refine ⟨?_, (div_lt_div_iff_of_pos_right hd').2 ?_, abs_incr d hd hg ha, abs_incr d hd hg hb⟩
  · unfold Real.logb at h₁ h₃
    simp only [div_eq_mul_inv] at h₁ h₃ hquot ⊢
    linarith only [h₁, h₃, hquot]
  · have h : 4 / Real.log 2 < 6 := (div_lt_iff₀ h₂).2 (by linarith [Real.log_two_gt_d9])
    linarith

/-- The scalar inequality `(x+y)₊² ≤ x₊² + 2 x₊ y + y²`. -/
theorem pos_part_sq (x y : ℝ) :
    max (x + y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * max x 0 * y + y ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    rcases le_total 0 (x+y) with h | h
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (x+y)]
  · rw [max_eq_right hx]
    rcases le_total 0 (x+y) with h | h
    · rw [max_eq_left h]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ x + 2*y by linarith)]
    · rw [max_eq_right h]
      nlinarith [sq_nonneg y]

private lemma weight_splits (D : ℝ × ℝ) :
    (max D.1 0 + max D.2 0) * weight D = max D.1 0 ∧
    (max D.1 0 + max D.2 0) * (1-weight D) = max D.2 0 := by
  have hx := le_max_right D.1 (0 : ℝ)
  have hy := le_max_right D.2 (0 : ℝ)
  unfold weight
  split_ifs with h
  · constructor <;> field_simp
    ring
  · constructor <;> linarith

/-- The step increase of the potential is at most `1152` at every node with `‖D°‖₁ ≤ 36 d`
(which holds at every depth at most `d`). -/
theorem potential_step (d : ℕ) (hd : 1 ≤ d) (D : ℝ × ℝ) (hD : max D.1 0 + max D.2 0 ≤ 36 * d)
    (i : ℕ) (hi1 : 1 ≤ i) (hi5 : i ≤ 5) (s : Bool) :
    L (step d D i s) ≤ L D + 1152 := by
  let p := (step d D i s).1 - D.1
  let q := (step d D i s).2 - D.2
  let m := max D.1 0 + max D.2 0
  have hm : 0 ≤ m := add_nonneg (le_max_right ..) (le_max_right ..)
  obtain ⟨hw, h₇, hp, hq⟩ := step_bound d hd D i hi1 hi5 s
  change weight D * p + (1-weight D) * q ≤ _ at hw
  have hcross := mul_le_mul_of_nonneg_left (hw.trans h₇.le) hm
  obtain ⟨hx, hy⟩ := weight_splits D
  change m * _ = _ at hx hy
  rw [mul_add, ← mul_assoc, hx, ← mul_assoc, hy] at hcross
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcap : m * (7/d) ≤ 252 := by
    rw [← mul_div_assoc, div_le_iff₀ hd']
    change m ≤ _ at hD
    linarith
  have hsq (z : ℝ) (h : |z| ≤ 18) : z^2 ≤ 324 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    nlinarith [mul_nonneg (by linarith : 0 ≤ z+18) (sub_nonneg.mpr h₂)]
  have h₁ := pos_part_sq D.1 p
  have h₂ := pos_part_sq D.2 q
  have he₁ : D.1 + p = (step d D i s).1 := by dsimp [p]; ring
  have he₂ : D.2 + q = (step d D i s).2 := by dsimp [q]; ring
  rw [he₁] at h₁
  rw [he₂] at h₂
  unfold L
  linarith only [h₁, h₂, hcross, hcap, hsq p hp, hsq q hq]

/-- At depth k each signed coordinate is at most 18k. This accounts for the
positive-part budget needed before applying the potential step to the next edge. -/
private lemma walk_potential (d : ℕ) (hd : 1 ≤ d) (path : List (ℕ × Bool))
    (hidx : ∀ e ∈ path, 1 ≤ e.1 ∧ e.1 ≤ 5) (k : ℕ) (D : ℝ × ℝ)
    (hlen : k + path.length ≤ d) (hx : D.1 ≤ 18*k) (hy : D.2 ≤ 18*k)
    (hL : L D ≤ 1152*k) : L (walk d D path) ≤ 1152*((k+path.length : ℕ):ℝ) := by
  induction path generalizing D k with
  | nil => simpa [walk] using hL
  | cons e es ih =>
    obtain ⟨hi, hi'⟩ := hidx e (by simp)
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (by omega : k ≤ d)
    have hk0 : 0 ≤ 18 * (k : ℝ) := by positivity
    have hD : max D.1 0 + max D.2 0 ≤ 36*d := by
      linarith [max_le hx hk0, max_le hy hk0]
    have hstep := potential_step d hd D hD e.1 hi hi' e.2
    obtain ⟨_, _, ha, hb⟩ := step_bound d hd D e.1 hi hi' e.2
    have H := ih (fun a ha => hidx a (List.mem_cons_of_mem _ ha)) (k+1)
      (step d D e.1 e.2) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen)
      (by push_cast; linarith [(abs_le.mp ha).2])
      (by push_cast; linarith [(abs_le.mp hb).2])
      (by push_cast; linarith)
    simpa [walk, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using H

/-- The deficit bound: at every node of depth at most `d`, reached from the root state `(0, 0)`,
`max(D₊, D₋) ≤ √(1152 d) ≤ 34 √d`. -/
theorem deficit_bound (d : ℕ) (hd : 1 ≤ d) (path : List (ℕ × Bool)) (hlen : path.length ≤ d)
    (hidx : ∀ e ∈ path, 1 ≤ e.1 ∧ e.1 ≤ 5) :
    max (walk d (0, 0) path).1 (walk d (0, 0) path).2 ≤ Real.sqrt (1152 * d) ∧
      Real.sqrt (1152 * d) ≤ 34 * Real.sqrt d := by
  have H := walk_potential d hd path hidx 0 (0,0) (by simpa using hlen)
    (by norm_num) (by norm_num) (by norm_num [L])
  simp only [Nat.zero_add] at H
  have hL : L (walk d (0,0) path) ≤ 1152*d :=
    H.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) (by norm_num))
  unfold L at hL
  refine ⟨max_le ?_ ?_, ?_⟩
  · exact (le_max_left _ 0).trans (Real.le_sqrt_of_sq_le (by
      linarith [sq_nonneg (max (walk d (0,0) path).2 0)]))
  · exact (le_max_left _ 0).trans (Real.le_sqrt_of_sq_le (by
      linarith [sq_nonneg (max (walk d (0,0) path).1 0)]))
  · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1152)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by positivity)

private lemma ref_prod_nonneg (path : List (ℕ × Bool))
    (hidx : ∀ e ∈ path, 1 ≤ e.1 ∧ e.1 ≤ 5) :
    0 ≤ (path.map fun e => g e.1).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact (by norm_num : (0 : ℝ) ≤ 1/131072).trans (reference_range (hidx e he).1 (hidx e he).2).1

/-- Prepend one upward-rounded log loss to a telescoping product bound. -/
private lemma prepend_bound (d : ℕ) (hd : 1 ≤ d) {x z g p q Q : ℝ}
    (hg : 0 < g) (hp : 0 < p) (hq : 0 ≤ q)
    (h : (2:ℝ)^((x + incr d g p)-z) * q ≤ Q) :
    (2:ℝ)^(x-z) * (g*q) ≤ p*Q := by
  have hratio := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (div_pos hg hp)).1
    (incr_bounds d hd g p).1
  have hfac : (2:ℝ)^(-incr d g p) * g ≤ p := by
    rw [Real.rpow_neg (by norm_num), ← div_eq_inv_mul]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).2
    simpa only [mul_comm] using (div_le_iff₀ hp).1 hratio
  calc
    _ = ((2:ℝ)^(-incr d g p) * g) * (2^((x + incr d g p)-z) * q) := by
      rw [show x-z = -incr d g p + ((x+incr d g p)-z) by ring, Real.rpow_add (by norm_num)]
      ring
    _ ≤ _ := mul_le_mul hfac h (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hq) hp.le

private lemma walk_survival (d : ℕ) (hd : 1 ≤ d) (path : List (ℕ × Bool))
    (hidx : ∀ e ∈ path, 1 ≤ e.1 ∧ e.1 ≤ 5) (D : ℝ × ℝ) :
    (2:ℝ)^(D.1-(walk d D path).1) * (path.map fun e => g e.1).prod ≤ (survival d D path).1 ∧
    (2:ℝ)^(D.2-(walk d D path).2) * (path.map fun e => g e.1).prod ≤ (survival d D path).2 := by
  induction path generalizing D with
  | nil => simp [walk, survival]
  | cons e es ih =>
    obtain ⟨hi, hi'⟩ := hidx e (by simp)
    have hes := fun a (ha : a ∈ es) => hidx a (List.mem_cons_of_mem _ ha)
    have hq := ref_prod_nonneg es hes
    have hg : 0 < g e.1 := lt_of_lt_of_le (by norm_num) (reference_range hi hi').1
    obtain ⟨hv, hv'⟩ := weight_bounds D
    obtain ⟨hl, hm, hu, _⟩ := rounded_tilt_bounds d hd _ hv hv'
    obtain ⟨ha, hb⟩ := local_range hl (hm.trans hu) e.1 hi e.2
    obtain ⟨h₁, h₂⟩ := ih hes (step d D e.1 e.2)
    exact ⟨prepend_bound d hd hg (lt_of_lt_of_le (by norm_num) ha.1) hq h₁,
      prepend_bound d hd hg (lt_of_lt_of_le (by norm_num) hb.1) hq h₂⟩

/-- (3) along any path: both products of local survival probabilities are at least
`2^(-34√d) ∏ g_{iⱼ}`, for every path of length at most `d` from the root. -/
theorem path_survival (d : ℕ) (hd : 1 ≤ d) (path : List (ℕ × Bool)) (hlen : path.length ≤ d)
    (hidx : ∀ e ∈ path, 1 ≤ e.1 ∧ e.1 ≤ 5) :
    (2 : ℝ) ^ (-(34 * Real.sqrt d)) * (path.map fun e => g e.1).prod
        ≤ (survival d (0, 0) path).1 ∧
      (2 : ℝ) ^ (-(34 * Real.sqrt d)) * (path.map fun e => g e.1).prod
        ≤ (survival d (0, 0) path).2 := by
  obtain ⟨h₁, h₂⟩ := walk_survival d hd path hidx (0,0)
  obtain ⟨hm, hs⟩ := deficit_bound d hd path hlen hidx
  obtain ⟨hp, hq⟩ := max_le_iff.mp (hm.trans hs)
  have H {x : ℝ} (hx : x ≤ 34 * Real.sqrt d) :
      (2:ℝ)^(-(34 * Real.sqrt d)) ≤ 2^(0-x) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hg := ref_prod_nonneg path hidx
  exact ⟨(mul_le_mul_of_nonneg_right (H hp) hg).trans h₁,
    (mul_le_mul_of_nonneg_right (H hq) hg).trans h₂⟩

/-- (3) at a leaf of the family: along the path of a time word, whose index counts are the
multiplicities `h (1, 3, 9, 27, 216)` and `d = 256 h`, both products are at least `ε_h`. -/
theorem leaf_survival (h : ℕ) (hh : 1 ≤ h) (path : List (ℕ × Bool))
    (hidx : ∀ e ∈ path, 1 ≤ e.1 ∧ e.1 ≤ 5)
    (hcount : ∀ i ∈ Finset.Icc 1 5, (path.map Prod.fst).count i = mult h i) :
    eps h ≤ (survival (256 * h) (0, 0) path).1 ∧ eps h ≤ (survival (256 * h) (0, 0) path).2 := by
  let indices := path.map Prod.fst
  have hs : indices.toFinset = Finset.Icc 1 5 := by
    ext i
    rw [List.mem_toFinset, Finset.mem_Icc]
    constructor
    · intro hi
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
      exact hidx e he
    · intro ⟨hi, hi'⟩
      apply List.count_pos_iff.mp
      change 0 < (path.map Prod.fst).count i
      rw [hcount i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)]
      interval_cases i <;> simp [mult] <;> omega
  have hsum : (∑ i ∈ Finset.Icc 1 5, mult h i) = 256*h := by
    rw [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
    simp [mult]; omega
  have hlen : path.length = 256*h := calc
    path.length = indices.length := (List.length_map Prod.fst).symm
    _ = ∑ i ∈ indices.toFinset, indices.count i := (List.sum_toFinset_count_eq_length _).symm
    _ = ∑ i ∈ Finset.Icc 1 5, mult h i := by rw [hs]; exact Finset.sum_congr rfl hcount
    _ = _ := hsum
  have hprod : (path.map fun e => g e.1).prod = ∏ i ∈ Finset.Icc 1 5, g i ^ mult h i := calc
    _ = (indices.map g).prod := by simp [indices, List.map_map, Function.comp_def]
    _ = ∏ i ∈ indices.toFinset, g i ^ indices.count i := Finset.prod_list_map_count indices g
    _ = _ := by
      rw [hs]
      exact Finset.prod_congr rfl (fun i hi => congrArg (fun n : ℕ => g i ^ n) (hcount i hi))
  simpa only [eps, ← hprod] using path_survival (256*h) (by omega) path hlen.le hidx

end CalibrationStep
