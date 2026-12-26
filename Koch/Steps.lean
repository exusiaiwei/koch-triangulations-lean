module
public import Koch.Products
public import Koch.Thin
import Mathlib.Tactic.Ring

/-! Propagation of lower bounds. Test the order on the original integer
lattice. Only the interpolation step uses tests restricted to a coarser grid. -/
@[expose] public section
namespace Koch

variable {p : Profile} {a y q : List ℕ} {d e r k e' B : ℕ}

def Valid (p : Profile) (a : List ℕ) (d e : ℕ) : Prop :=
  ∀ f : Test, Admissible f → 2^e * act a (fun i => f (d*i)) ≤ p f

lemma Valid.square (v : Valid p a d e) (hp : Lin p)
    (F : ℕ → Test) (hl : ∀ j, Admissible (fun i => F i j)) (hr : ∀ i, Admissible (F i)) :
    2^(2*e) * sq a (fun i j => F (d*i) (d*j)) ≤ p (fun i => p (F i)) := by
  have ha : Admissible (fun i => p (F i)) := by
    refine ⟨⟨fun i j hij => hp.mono fun t => (hl t).1.1 hij, fun i => ?_⟩, ?_⟩
    · rw [← hp, ← hp.scale]
      exact hp.mono fun t => (hl t).1.2 i
    · rw [← hp.scale]
      exact hp.mono fun t => (hl t).2
  rw [two_mul, pow_add, mul_assoc, sq, ← (act_lin a).scale]
  refine le_trans ?_ (v _ ha)
  exact Nat.mul_le_mul_left _ ((act_lin a).mono fun i => v (F (d*i)) (hr _))

lemma fusion_grid (hd : 0 < d) (hc : checkFusion B d a y = true)
    (f : Test) (hf : Nice f) :
    act y (fun i => f (d*i)) ≤ 2 * sq a (fun i j => fusion (d*i) (d*j) f) := by
  have h := congrArg (fun p : Profile => p (fun i => f (d*i)))
    (checkFusion_spec a y d B hc)
  change whole a d (fun i => f (d*i)) = ends a y d (fun i => f (d*i)) at h
  unfold ends whole at h
  apply Nat.le_of_add_le_add_right
    (b := (d-1)*(sq a (fun i j => f (d * gap i j)) + sq a (fun i j => f (d*(i+j)))))
  rw [← h, ← sq_scale, ← sq_scale, ← sq_add, ← sq_scale, ← sq_add]
  exact (act_lin a).mono fun i => (act_lin a).mono fun j => trapezoid hf d i j hd

lemma rescale {x y z w : ℕ} {double : Bool}
    (h₁ : 2^r * x ≤ 2^(cost double) * y)
    (h₂ : y ≤ 2^k * z) (h₃ : 2^(2*e) * z ≤ w)
    (he : e' + (cost double + k) = 2*e + r) :
    2^e' * x ≤ w := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := cost double + k) (by decide))
  calc
    _ = 2^(2*e) * (2^r * x) := by
      rw [← mul_assoc, ← pow_add, add_comm _ e', he, pow_add, mul_assoc]
    _ ≤ 2^(2*e) * (2^(cost double) * (2^k*z)) :=
      Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_left _ h₂))
    _ = 2^(cost double + k) * (2^(2*e) * z) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₃

variable {double : Bool}

theorem Valid.fuse (v : Valid p a d e) (hp : Lin p) (hd : 0 < d)
    (hc : checkFusion B d a y = true)
    (ht : cutCheck (2^r) q (shrink double y) = true)
    (he : e' + (cost double+1) = 2*e + r) :
    Valid (join fusion p p) q (stride double d) e' := by
  intro f hf
  exact rescale (k := 1) (shrink_le q y r d double hf.1 ht) (fusion_grid hd hc f hf.1)
    (v.square hp (fun i j => fusion i j f) (nice_fusion_left hf) (nice_fusion_right hf)) he

theorem Valid.add (v : Valid p a d e) (hp : Lin p)
    (hc : checkPlus B a y = true)
    (ht : cutCheck (2^r) q (shrink double y) = true)
    (he : e' + (cost double+0) = 2*e + r) :
    Valid (join plus p p) q (stride double d) e' := by
  intro f hf
  have hg : act y (fun i => f (d*i)) ≤ 2^0 * sq a (fun i j => plus (d*i) (d*j) f) := by
    rw [checkPlus_spec a y B hc]
    simp only [plus, mul_add, pow_zero, one_mul, le_refl]
  exact rescale (k := 0) (shrink_le q y r d double hf.1 ht) hg
    (v.square hp (fun i j => plus i j f) (nice_plus_left hf) (nice_plus_right hf)) he

structure State where
  d : ℕ
  eu : ℕ
  el : ℕ
  u : List ℕ
  l : List ℕ

def Verified (s : ℕ) (t : State) : Prop :=
  0 < t.d ∧ Valid (koch s).1 t.u t.d t.eu ∧ Valid (koch s).2 t.l t.d t.el

def init : State := ⟨1, 0, 0, [1,1], [1,1]⟩

theorem initial : Verified 0 init := by
  have h : Valid seed [1,1] 1 0 := by
    intro f _
    simp [act, seed]
  exact ⟨by decide, h, h⟩

def checkStep (B : ℕ) (t t' : State) (double : Bool) (ru rl : ℕ)
    (yu yl : List ℕ) : Bool :=
  checkFusion B t.d t.l yu && checkPlus B t.u yl &&
  cutCheck (2^ru) t'.u (shrink double yu) &&
  cutCheck (2^rl) t'.l (shrink double yl) &&
  decide (t'.d = stride double t.d ∧
    t'.eu + (cost double+1) = 2*t.el + ru ∧
    t'.el + (cost double+0) = 2*t.eu + rl)

theorem advance {s : ℕ} {t t' : State} {ru rl : ℕ} {yu yl : List ℕ}
    (h : Verified s t) (hc : checkStep B t t' double ru rl yu yl = true) :
    Verified (s+1) t' := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hu, hl⟩, cu⟩, cl⟩, hd, eu, el⟩ := hc
  obtain ⟨hp, up, lo⟩ := h
  unfold Verified
  rw [hd]
  exact ⟨by unfold stride; split <;> omega,
    lo.fuse (koch_lin s).2 hp hu cu eu, up.add (koch_lin s).1 hl cl el⟩

end Koch
