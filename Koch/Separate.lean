module
public import Koch.Bridge
import Mathlib.Tactic.Ring

/-!
Separate two finite configurations by translation. First choose a direction
parallel to no internal chord of either configuration. Along this direction
each mixed triple forbids at most one translation parameter.
-/

@[expose] public section
noncomputable section
namespace Koch
open Filter

variable {m n : ℕ}

private lemma avoid_linear (a b : ℝ) (h : a = 0 → b ≠ 0) :
    ∀ᶠ t : ℝ in atTop, b + t*a ≠ 0 := by
  by_cases ha : a = 0
  · exact Eventually.of_forall fun _ => by simpa [ha] using h ha
  · refine (eventually_gt_atTop (-b/a)).mono fun t ht he => ?_
    exact ht.ne' ((eq_div_iff ha).mpr (eq_neg_of_add_eq_zero_right he))

private def slopeDet (p q : Point) (a : ℝ) : ℝ :=
  (p.2-q.2) + a*(q.1-p.1)

private lemma good_directions (P : Configuration m) (hp : GeneralPosition P) :
    ∀ᶠ a : ℝ in atTop, ∀ i j, i ≠ j → slopeDet (P i) (P j) a ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hij => (hij h).elim
  · have hne : (P j).1 - (P i).1 = 0 → (P i).2 - (P j).2 ≠ 0 := by
      intro hx hy
      exact hp.1.ne h (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy))
    exact (avoid_linear _ _ hne).mono fun _ ht _ => ht

private lemma shift_gp (Q : Configuration n) (hq : GeneralPosition Q) (v : Point) :
    GeneralPosition (fun j => Q j + v) := by
  refine ⟨fun _ _ h => hq.1 (add_right_cancel h), ?_⟩
  intro i j k hij hjk hik
  simpa only [orient, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
    using hq.2 i j k hij hjk hik

private lemma cyclic_ne (p q r : Point) (h : orient q r p ≠ 0) : orient p q r ≠ 0 := by
  rwa [show orient p q r = orient q r p by unfold orient; ring]

private lemma append_gp (P : Configuration m) (Q : Configuration n)
    (hp : GeneralPosition P) (hq : GeneralPosition Q)
    (hs : ∀ i j, (P i).1 < (Q j).1)
    (hpq : ∀ i j k, i ≠ j → orient (P i) (P j) (Q k) ≠ 0)
    (hqp : ∀ i j k, i ≠ j → orient (Q i) (Q j) (P k) ≠ 0) :
    GeneralPosition (Fin.append P Q) := by
  constructor
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Fin.castAdd_inj, Fin.natAdd_inj]
    · exact fun h => hp.1 h
    · exact fun h => ((hs _ _).ne (congrArg Prod.fst h)).elim
    · exact fun h => ((hs _ _).ne' (congrArg Prod.fst h)).elim
    · exact fun h => hq.1 h
  · intro i j k
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> cases k using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Ne, Fin.castAdd_inj, Fin.natAdd_inj] <;>
      intro hij hjk hik
    · exact hp.2 _ _ _ hij hjk hik
    · exact hpq _ _ _ hij
    · exact cyclic_ne _ _ _ (cyclic_ne _ _ _ (hpq _ _ _ (Ne.symm hik)))
    · exact cyclic_ne _ _ _ (hqp _ _ _ hjk)
    · exact cyclic_ne _ _ _ (hpq _ _ _ hjk)
    · exact cyclic_ne _ _ _ (cyclic_ne _ _ _ (hqp _ _ _ (Ne.symm hik)))
    · exact hqp _ _ _ hij
    · exact hq.2 _ _ _ hij hjk hik

/-- A translate of Q strictly to the right of P, with the union still in
general position. No nonemptiness or coordinate restrictions are needed. -/
theorem separate {m n : ℕ} (P : Configuration m) (Q : Configuration n)
    (hp : GeneralPosition P) (hq : GeneralPosition Q) :
    ∃ v : Point, GeneralPosition (Fin.append P (fun j => Q j + v)) ∧
      ∀ i j, (P i).1 < (Q j + v).1 := by
  obtain ⟨a, ha, hb⟩ := ((good_directions P hp).and (good_directions Q hq)).exists
  let v (t : ℝ) : Point := (t,t*a)
  have hs : ∀ᶠ t in atTop, ∀ i j, (P i).1 < (Q j + v t).1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (eventually_gt_atTop ((P i).1-(Q j).1)).mono fun _ h => sub_lt_iff_lt_add'.mp h
  have hpq : ∀ᶠ t in atTop, ∀ i j k, i ≠ j → orient (P i) (P j) (Q k + v t) ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hij => (hij h).elim
    · refine (avoid_linear (slopeDet (P i) (P j) a) (orient (P i) (P j) (Q k))
        (fun he => (ha i j h he).elim)).mono fun t ht _ => ?_
      convert ht using 1
      simp only [v, slopeDet, orient, Prod.fst_add, Prod.snd_add]
      ring
  have hqp : ∀ᶠ t in atTop, ∀ i j k, i ≠ j → orient (Q i + v t) (Q j + v t) (P k) ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hij => (hij h).elim
    · refine (avoid_linear (-slopeDet (Q i) (Q j) a) (orient (Q i) (Q j) (P k))
        (fun he => (neg_ne_zero.mpr (hb i j h) he).elim)).mono fun t ht _ => ?_
      convert ht using 1
      simp only [v, slopeDet, orient, Prod.fst_add, Prod.snd_add]
      ring
  obtain ⟨t, hsep, hleft, hright⟩ := (hs.and (hpq.and hqp)).exists
  exact ⟨v t, append_gp P _ hp (shift_gp Q hq (v t)) hsep hleft hright, hsep⟩

end Koch
