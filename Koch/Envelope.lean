module
public import Koch.Profiles
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two-sided control of the growth rate of the Koch recurrence. All finite
bounds are expressed using natural numbers before taking logarithms.
-/
@[expose] public section
namespace Koch.Envelope
open Finset Filter Topology

def U (s : ℕ) := (koch s).1 one
def L (s : ℕ) := (koch s).2 one
def V (s : ℕ) := (koch s).1 dim
def W (s : ℕ) := (koch s).2 dim

def lower (s : ℕ) := U s * L s
def upper (s : ℕ) := 4 * U s ^ 2 * L s * V s * W s ^ 2

lemma fusion_dim (i j : ℕ) : fusion i j dim = dim i * dim j := by
  induction i generalizing j with
  | zero => simp [fusion, dim, gap]
  | succ i ih =>
    cases j with
    | zero => simp [fusion, dim, gap]
    | succ j =>
      rw [fusion_step, ih]
      unfold dim
      ring

lemma fusion_one (i j : ℕ) : fusion i j one = 2*min i j + 1 := by
  simp [fusion, one]

variable {p : Profile}

lemma p_const (hp : Lin p) (a : ℕ) : p (fun _ => a) = a * p one := by
  simpa only [one, mul_one] using hp.scale a one

lemma p_right (hp : Lin p) (f : Test) (a : ℕ) : p (fun i => f i * a) = a * p f := by
  simpa only [mul_comm a] using hp.scale a f

lemma u_step (s : ℕ) : L s ^ 2 ≤ U (s+1) ∧ U (s+1) ≤ L s * W s := by
  let p := (koch s).2
  have hp : Lin p := (koch_lin s).2
  change p one ^ 2 ≤ join fusion p p one ∧ join fusion p p one ≤ p one * p dim
  constructor
  · rw [_root_.sq, ← p_const hp]
    exact hp.mono fun i => hp.mono fun j => by rw [fusion_one]; unfold one; omega
  · rw [← p_right hp dim]
    exact hp.mono fun i => by
      rw [← p_const hp]
      exact hp.mono fun j => by rw [fusion_one]; unfold dim; omega

lemma l_step (s : ℕ) : L (s+1) = U s ^ 2 :=
  (p_const (koch_lin s).1 (U s)).trans (_root_.sq _).symm

lemma v_step (s : ℕ) : V (s+1) = W s ^ 2 := by
  let p := (koch s).2
  have hp : Lin p := (koch_lin s).2
  change join fusion p p dim = p dim ^ 2
  simp only [join, fusion_dim, hp.scale, p_right hp, _root_.sq]

lemma w_step (s : ℕ) : W (s+1) ≤ 2 * U s * V s := by
  let p := (koch s).1
  have hp : Lin p := (koch_lin s).1
  change join plus p p dim ≤ 2 * p one * p dim
  calc
    _ ≤ p (fun i => p (fun j => dim i + dim j)) := by
      exact hp.mono fun i => hp.mono fun j => by unfold plus dim; omega
    _ = _ := by
      rw [show (fun i => p (fun j => dim i + dim j)) =
          (fun i => dim i * p one + p dim) by
        funext i
        rw [hp (fun _ => dim i) dim, p_const hp]]
      rw [hp _ _, p_right hp, p_const hp]
      ring

theorem lower_step (s : ℕ) : lower s ^ 2 ≤ lower (s+1) := by
  unfold lower
  rw [l_step, mul_pow, mul_comm (U s ^ 2)]
  exact Nat.mul_le_mul_right _ (u_step s).1

theorem upper_step (s : ℕ) : upper (s+1) ≤ upper s ^ 2 := by
  unfold upper
  rw [v_step, l_step]
  calc
    _ ≤ 4 * (L s * W s) ^ 2 * U s ^ 2 * W s ^ 2 * (2 * U s * V s)^2 := by
      gcongr
      · exact (u_step s).2
      · exact w_step s
    _ = _ := by ring

lemma lower_pos (s : ℕ) : 0 < lower s := by
  induction s with
  | zero => decide
  | succ s ih => exact (pow_pos ih _).trans_le (lower_step s)

lemma dim_ge (hp : Lin p) : p one ≤ p dim := hp.mono fun i => by unfold one dim; omega

theorem between (s : ℕ) : lower s ^ 3 ≤ upper s := by
  have hu : U s ≤ V s := dim_ge (koch_lin s).1
  have hl : L s ≤ W s := dim_ge (koch_lin s).2
  calc
    _ = 1 * U s ^ 2 * L s * U s * L s ^ 2 := by unfold lower; ring
    _ ≤ upper s := by unfold upper; gcongr; norm_num

lemma upper_pos (s : ℕ) : 0 < upper s :=
  (pow_pos (lower_pos s) _).trans_le (between s)

/-- All relevant sites lie between zero and n, inclusive. -/
def Supported (p : Profile) (n : ℕ) : Prop :=
  ∀ f g : Test, (∀ i, i ≤ n → f i ≤ g i) → p f ≤ p g

lemma koch_support (s : ℕ) :
    Supported (koch s).1 (2^s) ∧ Supported (koch s).2 (2^s) := by
  induction s with
  | zero =>
    have h : Supported seed 1 := fun f g h => Nat.add_le_add (h 0 (Nat.zero_le _)) (h 1 le_rfl)
    exact ⟨h,h⟩
  | succ s ih =>
    rw [pow_succ]
    constructor
    · intro f g h
      apply ih.2
      intro i hi
      apply ih.2
      intro j hj
      unfold fusion
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      apply h
      unfold gap
      omega
    · intro f g h
      exact ih.1 _ _ fun i hi => ih.1 _ _ fun j hj => h (i+j) (by omega)

lemma dim_le {s : ℕ} (hp : Lin p) (h : Supported p (2^s)) :
    p dim ≤ 2^(s+2) * p one := by
  rw [← p_const hp]
  exact h _ _ fun i hi => by
    unfold dim
    rw [pow_add]
    have := Nat.two_pow_pos s
    omega

theorem gap_bound (s : ℕ) : upper s ≤ lower s ^ 3 * 2^(3*s+8) := by
  have hu : V s ≤ 2^(s+2)*U s := dim_le (koch_lin s).1 (koch_support s).1
  have hl : W s ≤ 2^(s+2)*L s := dim_le (koch_lin s).2 (koch_support s).2
  calc
    _ ≤ 4 * U s ^ 2 * L s * (2^(s+2) * U s) * (2^(s+2) * L s) ^ 2 := by
      unfold upper
      gcongr
    _ = _ := by
      unfold lower
      rw [show 3*s+8 = (s+2)*3+2 by omega, pow_add 2 ((s+2)*3) 2, pow_mul]
      ring

/-- Logarithms of the two finite bounds. -/
noncomputable def lowLog (s : ℕ) := Real.log (lower s) / (2:ℝ)^s
noncomputable def highLog (s : ℕ) := Real.log (upper s) / (3*(2:ℝ)^s)
noncomputable def width (s : ℕ) := (3*(s:ℝ)+8) * Real.log 2 / (3*(2:ℝ)^s)

lemma lowLog_mono : Monotone lowLog := by
  apply monotone_nat_of_le_succ
  intro s
  have hp : (0:ℝ) < lower s := by exact_mod_cast lower_pos s
  have h := Real.log_le_log (pow_pos hp 2) (show (lower s : ℝ)^2 ≤ lower (s+1) by
    exact_mod_cast lower_step s)
  rw [Real.log_pow] at h
  norm_num at h
  unfold lowLog
  rw [pow_succ]
  field_simp
  linarith

lemma highLog_anti : Antitone highLog := by
  apply antitone_nat_of_succ_le
  intro s
  have hp : (0:ℝ) < upper (s+1) := by exact_mod_cast upper_pos (s+1)
  have h := Real.log_le_log hp (show (upper (s+1):ℝ) ≤ (upper s : ℝ)^2 by
    exact_mod_cast upper_step s)
  rw [Real.log_pow] at h
  norm_num at h
  unfold highLog
  rw [pow_succ]
  field_simp
  linarith

lemma lowLog_le (s : ℕ) : lowLog s ≤ highLog s := by
  have hp : (0:ℝ) < lower s := by exact_mod_cast lower_pos s
  have h := Real.log_le_log (pow_pos hp 3) (show (lower s : ℝ)^3 ≤ upper s by
    exact_mod_cast between s)
  rw [Real.log_pow] at h
  norm_num at h
  unfold lowLog highLog
  field_simp
  linarith

lemma highLog_le (s : ℕ) : highLog s ≤ lowLog s + width s := by
  have hp : (0:ℝ) < upper s := by exact_mod_cast upper_pos s
  have hq : (0:ℝ) < lower s := by exact_mod_cast lower_pos s
  have h := Real.log_le_log hp (show (upper s:ℝ) ≤ (lower s:ℝ)^3 * (2:ℝ)^(3*s+8) by
    exact_mod_cast gap_bound s)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  push_cast at h
  unfold lowLog highLog width
  field_simp
  linarith

lemma width_tendsto : Tendsto width atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have k := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
  simp only [pow_one] at h
  simp only [pow_zero] at k
  have hk := ((h.const_mul 3).add (k.const_mul 8)).mul_const (Real.log 2 / 3)
  simp only [mul_zero, zero_add, zero_mul] at hk
  refine hk.congr ?_
  exact fun s => by unfold width; ring

noncomputable def logRate := ⨆ s, lowLog s
noncomputable def rate := Real.exp logRate

lemma bound_all (i j : ℕ) : lowLog i ≤ highLog j := by
  rcases Nat.le_total i j with hij | hij
  · exact (lowLog_mono hij).trans (lowLog_le j)
  · exact (lowLog_le i).trans (highLog_anti hij)

lemma low_bdd : BddAbove (Set.range lowLog) :=
  ⟨highLog 0, by rintro x ⟨s,rfl⟩; exact bound_all s 0⟩

lemma lowLog_limit : Tendsto lowLog atTop (𝓝 logRate) :=
  tendsto_atTop_ciSup lowLog_mono low_bdd

lemma highLog_limit : Tendsto highLog atTop (𝓝 logRate) := by
  have hh := lowLog_limit.add width_tendsto
  rw [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lowLog_limit hh lowLog_le highLog_le

/-- Each exact profile pair supplies both bounds for the common limit. -/
theorem finite_bounds (s : ℕ) :
    (lower s:ℝ) ^ ((1:ℝ) / 2^s) ≤ rate ∧
    rate ≤ (upper s:ℝ) ^ ((1:ℝ) / (3*2^s)) := by
  have hl : (0:ℝ) < lower s := by exact_mod_cast lower_pos s
  have hu : (0:ℝ) < upper s := by exact_mod_cast upper_pos s
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hu,
    mul_one_div, mul_one_div, rate, Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨le_ciSup low_bdd s, ciSup_le (fun i => bound_all i s)⟩

theorem lower_limit :
    Tendsto (fun s => (lower s:ℝ) ^ ((1:ℝ) / 2^s)) atTop (𝓝 rate) := by
  refine lowLog_limit.rexp.congr (fun s => ?_)
  have hl : (0:ℝ) < lower s := by exact_mod_cast lower_pos s
  rw [Real.rpow_def_of_pos hl, mul_one_div]
  rfl

theorem upper_limit :
    Tendsto (fun s => (upper s:ℝ) ^ ((1:ℝ) / (3*2^s))) atTop (𝓝 rate) := by
  refine highLog_limit.rexp.congr (fun s => ?_)
  have hu : (0:ℝ) < upper s := by exact_mod_cast upper_pos s
  rw [Real.rpow_def_of_pos hu, mul_one_div]
  rfl

/-! The raw RW profiles. On the upper side a full triangulation has
one visible edge. In the opposite orientation the two subchains each
contribute one visible edge, except at the initial single edge. -/

def point (i : ℕ) : Test := fun k => if k=i then 1 else 0
def fullU (s : ℕ) := (raw s).1 (point 1)
def fullL (s : ℕ) := (raw s).2 (point (if s=0 then 1 else 2))
def tri (s : ℕ) := fullU s * fullL s

def RawBound (p : Profile) (n : ℕ) : Prop :=
  Lin p ∧ ∀ f g : Test, (∀ i, 0 < i → i ≤ n → f i ≤ g i) → p f ≤ p g

lemma convex_lin (i j : ℕ) : Lin (convex i j) := by
  intro f g
  simp only [convex, paths, Nat.mul_add, sum_add_distrib]
  ac_rfl

lemma raw_bound (s : ℕ) :
    RawBound (raw s).1 (2^s) ∧ RawBound (raw s).2 (2^s) := by
  induction s with
  | zero =>
    have h : RawBound (fun f => f 1) 1 :=
      ⟨fun _ _ => rfl, fun _ _ h => h 1 Nat.one_pos le_rfl⟩
    exact ⟨h,h⟩
  | succ s ih =>
    rw [pow_succ]
    constructor
    · refine ⟨ih.2.1.bi ih.2.1 convex_lin, ?_⟩
      intro f g h
      apply ih.2.2
      intro i hi hin
      apply ih.2.2
      intro j hj hjn
      unfold convex paths
      refine Nat.add_le_add (h (i+j) (by omega) (by omega)) (sum_le_sum ?_)
      intro a ha
      apply sum_le_sum
      intro b hb
      rw [mem_range] at ha hb
      exact Nat.mul_le_mul_left _ (h _ (by omega) (by omega))
    · refine ⟨ih.1.1.bi ih.1.1 plus_lin, ?_⟩
      intro f g h
      exact ih.1.2 _ _ fun i hi hin => ih.1.2 _ _ fun j hj hjn =>
        h (i+j) (by omega) (by omega)

lemma fullL_step (s : ℕ) : fullL (s+1) = fullU s ^ 2 := by
  let p := (raw s).1
  have hp : RawBound p (2^s) := (raw_bound s).1
  have hh (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : plus i j (point 2) =
      point 1 i * point 1 j := by
    unfold plus point
    split_ifs <;> omega
  change join plus p p (point 2) = p (point 1) ^ 2
  calc
    _ = p (fun i => p (fun j => point 1 i * point 1 j)) := by
      exact Nat.le_antisymm
        (hp.2 _ _ fun i hi _ => hp.2 _ _ fun j hj _ => (hh _ _ hi hj).le)
        (hp.2 _ _ fun i hi _ => hp.2 _ _ fun j hj _ => (hh _ _ hi hj).ge)
    _ = _ := by simp only [hp.1.scale, p_right hp.1, _root_.sq]

lemma U_raw (s : ℕ) : U s = (raw s).1 (fun k => 2^k) := by
  unfold U
  rw [← (koch_change s).1]
  simp only [change, shift_one]

lemma L_raw (s : ℕ) : L s = (raw s).2 (fun k => 2^k) := by
  unfold L
  rw [← (koch_change s).2]
  simp only [change, shift_one]

lemma lin_sum (hp : Lin p) (F : ℕ → Test) (n : ℕ) :
    p (fun k => ∑ i ∈ range n, F i k) = ∑ i ∈ range n, p (F i) := by
  induction n with
  | zero => simp [hp.zero]
  | succ n ih =>
    simp only [sum_range_succ, hp _ _, ih]

lemma large_site {n : ℕ} (hn : 0 < n) (hp : RawBound p n) :
    ∃ i < n, p (fun k => 2^k) ≤ n * (2^(i+1) * p (point (i+1))) := by
  let F (i : ℕ) : Test := fun k => 2^(i+1)*point (i+1) k
  obtain ⟨i,hi,hm⟩ := (range n).exists_max_image (fun i => p (F i)) (nonempty_range_iff.mpr hn.ne')
  refine ⟨i,mem_range.mp hi,?_⟩
  calc
    _ ≤ p (fun k => ∑ i ∈ range n, F i k) := by
      apply hp.2
      intro k hk hkn
      have hh := single_le_sum (f:=fun i => F i k) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega : k-1 < n))
      simpa only [F, show k-1+1=k by omega, point, ite_true, mul_one] using hh
    _ = ∑ i ∈ range n, p (F i) := lin_sum hp.1 _ _
    _ ≤ ∑ _ ∈ range n, p (F i) := sum_le_sum hm
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_range]
      exact congrArg (n * ·) (hp.1.scale _ _)

lemma hit (hp : Lin p) (f : Test) (i : ℕ) : f i * p (point i) ≤ p f := by
  rw [← hp.scale]
  apply hp.mono
  intro j
  by_cases h : j=i <;> simp [point,h]

lemma diag_entry (i : ℕ) : i.centralBinom ≤ convex (i+1) (i+1) (point 1) := by
  let F (a b : ℕ) := (a+b).choose a * point 1 (i+1+(i+1)-1-a-b)
  have hi := mem_range.mpr (Nat.lt_succ_self i)
  have h : F i i ≤ paths (i+1) (i+1) (point 1) :=
    (single_le_sum (f:=F i) (fun _ _ => Nat.zero_le _) hi).trans
      (single_le_sum (f:=fun a => ∑ b ∈ range (i+1), F a b) (fun _ _ => Nat.zero_le _) hi)
  have he : F i i = i.centralBinom := by
    simp [F, point, Nat.centralBinom, two_mul]
  rw [he] at h
  exact h.trans (Nat.le_add_left _ _)

lemma diag (hp : Lin p) (i : ℕ) :
    i.centralBinom * p (point (i+1)) ^ 2 ≤ join convex p p (point 1) := by
  rw [_root_.sq, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (diag_entry i)).trans
    (hit hp (fun j => convex (i+1) j (point 1)) (i+1)))).trans
      (hit hp (fun a => p (fun j => convex a j (point 1))) (i+1))

/-- A single well-chosen diagonal term suffices up to a polynomial factor. -/
lemma diagonal_bound (s : ℕ) : L s ^ 2 ≤ 2^(3*s+3) * fullU (s+1) := by
  let p := (raw s).2
  have hp : RawBound p (2^s) := (raw_bound s).2
  obtain ⟨i,hi,h⟩ := large_site (Nat.two_pow_pos s) hp
  have hx : (2^(i+1))^2 ≤ 2^(s+3) * i.centralBinom := by
    calc
      _ = 4 * (4^i) := by rw [pow_right_comm 2 (i+1) 2, show (2:ℕ)^2=4 by decide, pow_succ 4 i]; exact mul_comm _ _
      _ ≤ 4 * ((2*i+1)*i.centralBinom) :=
        Nat.mul_le_mul_left _ (Nat.four_pow_le_two_mul_add_one_mul_centralBinom i)
      _ = (4*(2*i+1))*i.centralBinom := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [pow_add]; omega)
  rw [L_raw]
  calc
    _ ≤ (2^s * (2^(i+1) * p (point (i+1))))^2 := Nat.pow_le_pow_left h _
    _ = (2^s)^2 * ((2^(i+1))^2 * p (point (i+1))^2) := by rw [mul_pow,mul_pow]
    _ ≤ (2^s)^2 * ((2^(s+3) * i.centralBinom) * p (point (i+1))^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
    _ = 2^(3*s+3) * (i.centralBinom * p (point (i+1))^2) := by
      rw [show 3*s+3 = s*2+(s+3) by omega, pow_add _ (s*2), pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (diag hp.1 i)

lemma U_control (s : ℕ) : U s ≤ 2^(4*s+1) * fullU s := by
  cases s with
  | zero => decide
  | succ s =>
    have hw : W s ≤ 2^(s+2)*L s := dim_le (koch_lin s).2 (koch_support s).2
    calc
      _ ≤ L s * W s := (u_step s).2
      _ ≤ L s * (2^(s+2)*L s) := Nat.mul_le_mul_left _ hw
      _ = 2^(s+2)*L s^2 := by ring
      _ ≤ 2^(s+2)*(2^(3*s+3) * fullU (s+1)) :=
        Nat.mul_le_mul_left _ (diagonal_bound s)
      _ = _ := by
        rw [← Nat.mul_assoc, ← pow_add, show s+2+(3*s+3)=4*(s+1)+1 by omega]

lemma L_control (s : ℕ) : L s ≤ 2^(8*s+2) * fullL s := by
  cases s with
  | zero => decide
  | succ s =>
    rw [fullL_step, l_step]
    calc
      _ ≤ (2^(4*s+1)*fullU s)^2 := Nat.pow_le_pow_left (U_control s) _
      _ = 2^((4*s+1)*2) * fullU s ^ 2 := by rw [mul_pow, pow_mul]
      _ ≤ _ := by gcongr; omega

lemma tri_upper (s : ℕ) : tri s ≤ lower s := by
  unfold tri lower
  rw [U_raw, L_raw]
  have h (i j : ℕ) : point j i ≤ 2^i := by
    unfold point
    have := Nat.two_pow_pos i
    split <;> omega
  exact Nat.mul_le_mul ((raw_bound s).1.1.mono fun i => h i _)
    ((raw_bound s).2.1.mono fun i => h i _)

lemma tri_lower (s : ℕ) : lower s ≤ 2^(12*s+3) * tri s := by
  calc
    _ ≤ (2^(4*s+1) * fullU s) * (2^(8*s+2) * fullL s) := Nat.mul_le_mul (U_control s) (L_control s)
    _ = _ := by
      unfold tri
      rw [show 12*s+3 = (4*s+1)+(8*s+2) by omega, pow_add _ (4*s+1)]
      ring

/-- Uniform allowance for the polynomial factors for both full counts and
the finite twin-chain test. Its contribution to the logarithm vanishes. -/
lemma log_factor (s a b : ℕ) (hb : 0 < b) (ha : a ≤ 2^(12*s+3) * b) :
    Real.log (a:ℝ) / (2:ℝ)^s ≤ Real.log (b:ℝ) / (2:ℝ)^s + 12 * width s := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hg : Real.log (a:ℝ) ≤ ((12:ℝ)*s+3)*Real.log 2 + Real.log (b:ℝ) := by
    by_cases h : a = 0
    · have hpos := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
      rw [h, Nat.cast_zero, Real.log_zero]
      positivity
    · have ha' : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero h
      have hh := Real.log_le_log ha' (show (a:ℝ) ≤ (2:ℝ)^(12*s+3) * b by exact_mod_cast ha)
      rw [Real.log_mul (by positivity) hp.ne', Real.log_pow] at hh
      push_cast at hh
      exact hh
  unfold width
  field_simp
  linarith

lemma tri_pos (s : ℕ) : 0 < tri s := by
  have h := (lower_pos s).trans_le (tri_lower s)
  exact Nat.pos_of_mul_pos_left h

lemma tri_log_limit : Tendsto (fun s => Real.log (tri s:ℝ) / (2:ℝ)^s) atTop (𝓝 logRate) := by
  have hh := lowLog_limit.sub (width_tendsto.const_mul 12)
  rw [mul_zero, sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hh lowLog_limit
  · intro s
    exact sub_le_iff_le_add.mpr (log_factor s _ _ (tri_pos s) (tri_lower s))
  · intro s
    exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast tri_pos s) (by exact_mod_cast tri_upper s))
        (by positivity)

/-- Full triangulation counts in the RW recurrence have the same rate
as the two finite tests. Geometric realization is supplied by RW. -/
theorem tri_limit :
    Tendsto (fun s => (tri s:ℝ) ^ ((1:ℝ) / 2^s)) atTop (𝓝 rate) := by
  have h := tri_log_limit
  refine h.rexp.congr fun s => ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast tri_pos s : (0:ℝ) < tri s), mul_one_div]

lemma twin_bounds (s : ℕ) : lower s ≤ twin s ∧ twin s ≤ 2^(12*s+3)*lower s := by
  rw [twin_eval]
  change U s * L s ≤ U s * W s ∧ U s * W s ≤ 2^(12*s+3)*(U s * L s)
  refine ⟨Nat.mul_le_mul_left _ (dim_ge (koch_lin s).2), ?_⟩
  have hw : W s ≤ 2^(s+2)*L s := dim_le (koch_lin s).2 (koch_support s).2
  calc
    _ ≤ U s * (2^(s+2)*L s) := Nat.mul_le_mul_left _ hw
    _ = 2^(s+2)*(U s * L s) := by ring
    _ ≤ _ := by gcongr <;> omega

/-- In the limit over the seed size, RW's twin-chain formula also
converges to the same constant. -/
theorem twin_limit :
    Tendsto (fun s => (twin s:ℝ) ^ ((1:ℝ) / 2^s)) atTop (𝓝 rate) := by
  have hh := lowLog_limit.add (width_tendsto.const_mul 12)
  rw [mul_zero, add_zero] at hh
  have h : Tendsto (fun s => Real.log (twin s:ℝ) / (2:ℝ)^s) atTop (𝓝 logRate) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lowLog_limit hh
    · intro s
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast lower_pos s) (by exact_mod_cast (twin_bounds s).1))
        (by positivity)
    · intro s
      exact log_factor s _ _ (lower_pos s) (twin_bounds s).2
  refine h.rexp.congr fun s => ?_
  have hp : 0 < twin s := (lower_pos s).trans_le (twin_bounds s).1
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp : (0:ℝ) < twin s), mul_one_div]

/-- Normalization by the number of vertices instead of edges does not
change the result. -/
theorem tri_vertex_limit :
    Tendsto (fun s => (tri s:ℝ) ^ ((1:ℝ) / (2^s+1))) atTop (𝓝 rate) := by
  have h := tri_log_limit
  have k := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
  simp only [pow_zero] at k
  have hh' := h.div (k.const_add 1) (by norm_num)
  rw [add_zero, div_one] at hh'
  refine hh'.rexp.congr fun s => ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast tri_pos s : (0:ℝ) < tri s), mul_one_div]
  congr 1
  rw [Pi.div_apply]
  field_simp

end Koch.Envelope
