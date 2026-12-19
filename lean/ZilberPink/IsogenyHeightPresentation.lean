import ZilberPink.IsogenyHeightMarking
import ZilberPink.CMHeightPower

/-!
# Integral elliptic presentations under sums and pullbacks

The summands are independently re-markable in the integral
lattice. Their joint variation has one fixed polarization.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors
variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {I J : Type}
    {V : WeightedVariation M 1} {u : X → I → ℂ}

def Presentation (V : WeightedVariation M 1) (u : X → I → ℂ) : Prop :=
  (∀ x i, u x i ∉ twice) ∧ ∃ Q, (∀ x, V.V.Q x = Q) ∧
    ∀ x, ∃ P : Decomposition V.V.label (V.V.H x x) (periods (u x)), P.IntegralBlocks Q

theorem Presentation.reindex (h : Presentation V u) {v : X → J → ℂ} (f : J → I)
    (hf : Function.Surjective f) (he : ∀ x i, v x i = u x (f i)) : Presentation V v := by
  obtain ⟨ha,Q,hQ,h⟩ := h
  refine ⟨fun x i => by rw [he]; exact ha _ _,Q,hQ,fun x => ?_⟩
  obtain ⟨P,hp⟩ := h x
  have hv i : periods (v x) i = periods (u x) (f i) := by unfold periods; rw [he]
  exact ⟨_,hp.reindex f hf hv⟩

theorem Presentation.pullback (h : Presentation V u) {Y : Type} [TopologicalSpace Y] {m : ℕ}
    {N : ProjectiveModel Y m} {f : Y → X} (hf : N.RegularInCharts M f) :
    Presentation (WeightedVariation.pullback hf V) (u ∘ f) := by
  obtain ⟨ha,Q,hq,h⟩ := h
  exact ⟨fun x => ha (f x),Q,fun x => hq (f x),fun x => h (f x)⟩

theorem presentation_joint (A : Fin d → WeightedVariation M 1) (v : Fin d → X → I → ℂ)
    (h : ∀ i, Presentation (A i) (v i)) :
    Presentation (joint A) (fun x (p : Fin d × I) => v p.1 x p.2) := by
  induction d with
  | zero =>
    refine ⟨fun _ i => i.1.elim0,0,fun _ => Matrix.ext fun i => i.elim0,fun x => ?_⟩
    exact ⟨Decomposition.empty _,Decomposition.integralBlocks_empty _ _⟩
  | succ d ih =>
    let B := fun j : Fin d => A j.succ
    obtain ⟨_,Q,hq,hQ⟩ := h 0
    obtain ⟨_,R,hr,hR⟩ := ih B (fun i => v i.succ) (fun i => h i.succ)
    have he : joint A = (A 0).plus (joint B) := by unfold joint; rw [List.ofFn_succ]; rfl
    rw [he]
    refine ⟨fun x i => (h i.1).1 x i.2,HodgeSum.block Q R,fun x => ?_,fun x => ?_⟩
    · exact congrArg₂ HodgeSum.block (hq x) (hr x)
    obtain ⟨P,hp⟩ := hQ x
    obtain ⟨L,hl⟩ := hR x
    let f : Fin (d+1) × I → I ⊕ (Fin d × I) := fun p =>
      Fin.cases (Sum.inl p.2) (fun j => Sum.inr (j,p.2)) p.1
    have hf : Function.Surjective f := by
      rintro (i | ⟨j,i⟩)
      · exact ⟨(0,i),rfl⟩
      exact ⟨(j.succ,i),rfl⟩
    have hv (p : Fin (d+1) × I) : periods (fun p : Fin (d+1) × I => v p.1 x p.2) p =
        Sum.elim (periods (v 0 x)) (periods (fun p : Fin d × I => v p.1.succ x p.2)) (f p) := by
      obtain ⟨i,k⟩ := p
      induction i using Fin.cases <;> rfl
    exact ⟨(P.plus L).reindex f hf hv,(hp.plus hl).reindex f hf hv⟩

theorem presentation_elliptic (A : Parameter M) :
    Presentation (elliptic A.charts) (fun x (_ : Unit) => A.f x) :=
  ⟨fun x _ => by simp [twice,A.nonzero x,A.ne_one x],UpperCharts.form,fun _ => rfl,
    fun x => ⟨_,Decomposition.integralBlocks_single (I:=Unit) (A.charts.pos x x (A.charts.covers x))⟩⟩

theorem presentation_system (A : Fin d → Parameter M) :
    Presentation (system (fun i => (A i).charts)) (fun x i => (A i).f x) :=
  (presentation_joint _ _ (fun i => presentation_elliptic (A i))).reindex
    (fun i => (i,())) (fun ⟨i,_⟩ => ⟨i,rfl⟩) (fun _ _ => rfl)

theorem presentation_pair (A B : Parameter M) :
    Presentation (Factors.pair A B) (fun x => ![A.f x,B.f x]) := by
  let U : Fin 2 → Parameter M := ![A,B]
  have h : system (fun i => (U i).charts) = Factors.pair A B := by
    unfold system joint
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero,WeightedVariation.sum,WeightedVariation.sum_singleton]
    rfl
  have he : (fun x i => (U i).f x) = fun x => ![A.f x,B.f x] := by
    funext x i
    fin_cases i <;> rfl
  rw [← h,← he]
  exact presentation_system U

theorem presentation_standard : Presentation standard (values axis) :=
  (presentation_elliptic usual).reindex (fun (_ : Fin 1) => ()) (fun _ => ⟨0,rfl⟩)
    (fun x _ => (sub_zero (AffineLine.coord x)).symm)

theorem presentation_square : Presentation PeriodSquare.weightedPair PeriodSquare.coords :=
  presentation_pair PeriodSquare.A PeriodSquare.B

theorem Presentation.power (D B : ModelObj) {W : WeightedVariation B.M 1} {v : B.X → I → ℂ}
    (h : Presentation W v) (k : ℕ) : Presentation (D.joint B W k) (external D B v k) := by
  have he : D.joint B W k = joint (fun i => WeightedVariation.pullback (D.slot_regular B k i) W) := by
    unfold ModelObj.joint ModelObj.slotList joint
    rw [List.ofFn_eq_map]
  rw [he]
  exact presentation_joint _ _ (fun i => h.pullback (D.slot_regular B k i))

end
end ZilberPink.Legendre.IsogenyHeight
