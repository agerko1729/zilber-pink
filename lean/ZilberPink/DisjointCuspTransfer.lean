import ZilberPink.DisjointCuspClass
import ZilberPink.DisjointCuspProduct

/-!
# Projecting a divisor onto selected Legendre parameters

Away from a proper closed subset a divisor loses at most one
dimension in the image. The hypothesis on the defect of the
source forces the projected ambient image to have codimension
at most one if the selected parameters are independent.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates ModelObj Factors AffineLine TriangleCusp
noncomputable section

variable {S D : ModelObj} {π : S.X → D.X} (hπ : S.M.RegularInCharts D.M π)
    {Y : Subvariety S.X}

def Bound (Y : Subvariety S.X) (Q : Subvariety S.X → Prop) : Prop :=
  ∃ A : Set S.X, IsClosed A ∧ ¬ (Y : Set S.X) ⊆ A ∧ ∀ Z ≤ Y, sdim Y ≤ sdim Z+1 → Q Z → (Z : Set S.X) ⊆ A

theorem Bound.lift {P : Subvariety S.X → Prop} {Q : Subvariety D.X → Prop}
    (hb : Bound (hπ.imageClosure Y) Q) (he : ∀ Z ≤ Y, P Z → Q (hπ.imageClosure Z)) : Bound Y P := by
  obtain ⟨A,hA,hn,hs⟩ := hb
  have hi : ¬ (Y : Set S.X) ⊆ π ⁻¹' A := fun h => hn (closure_minimal (image_subset_iff.mpr h) hA)
  obtain ⟨ht,hh⟩ := bounds_join ⟨isClosed_closure,(hπ.exceptional_lt Y).not_ge⟩ ⟨hA.preimage hπ.continuous,hi⟩
  refine ⟨_,ht,hh,fun Z hz hd hp => ?_⟩
  by_cases h : (Z : Set S.X) ⊆ hπ.exceptional Y
  · exact h.trans subset_union_left
  have hle : hπ.imageClosure Z ≤ hπ.imageClosure Y := closure_mono (image_mono hz)
  obtain ⟨W,_,hw,_,hr⟩ := hπ.liftsDimensions_of_not_subset Y Z hz h _ hle le_rfl
  have hu := (sdim_strictMono S.smooth.1).monotone hw
  have hl := hs _ hle (by omega) (he Z hz hp)
  exact fun x hx => Or.inr (hl (subset_closure ⟨x,hx,rfl⟩))

variable {I : Type} [Finite I] {f : I → S.X → Space twice}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) (hi : Function.Injective (values f))
    {x : S.X} (hx : x ∈ (Y : Set S.X)) (hp : Pattern f Y (values f x))
    (hd : ((parameterClasses (values f x)).ncard:ℤ) ≤ sdim Y + 1)

include hf hi hp hd in
theorem projection_dim {k : ℕ} {g : Fin k → D.X → Space twice} (e : Fin k → I)
    (he : Free (values f x ∘ e)) (hu : ∀ x j, f (e j) x = g j (π x)) :
    (k:ℤ) ≤ sdim (hπ.imageClosure Y) + 1 := by
  have h := hp.projection_dimension hπ hf (fun _ _ h => hi (Prod.mk.inj h).2) e hu
  rw [he.rank,Nat.card_fin] at h
  omega

theorem dimension_ordinary {k : ℕ} (Z : Subvariety (power k).X) : sdim Z ≤ (joint k).V.data.a Z := by
  have h := (standardParameters.power origin line k).dimension_le (origin.param_regular line k)
    (external_regular origin line k regular_axis_gain) (external_injective origin line k injective_axis_gain) Z
  rwa [origin_dimension,zero_add] at h

theorem bound_triple {C : Subvariety (power 3).X} (hd : 2 ≤ sdim C) (ha : (joint 3).V.data.a C = 3) :
    Bound C (fun Z => (joint 3).V.data.a Z ≤ 1) := by
  obtain ⟨D,hD,hn,h⟩ := ordinary_positive_drops_of_domain_le_three 3 C ha.le
  refine ⟨D,hD,hn.not_ge,fun Z hz ht hh => h Z hz (by omega) ?_⟩
  have hu := dimension_ordinary Z
  change (joint 3).V.data.a Z - sdim Z < (joint 3).V.data.a C - sdim C
  omega

include hf hi hx hp hd in
theorem select_triple (e : Fin 3 → I) (he : Free (values f x ∘ e)) :
    Bound Y (fun Z => ∃ v, Pattern f Z v ∧ Low (v ∘ e)) := by
  let b := Classical.arbitrary origin.X
  let g := S.powerMap origin line (fun _ => b) (f ∘ e)
  have h : S.M.RegularInCharts (power 3).M g :=
    S.regular_powerMap origin line (S.M.regular_const origin.M b) (fun i => hf _)
  have hh (t : S.X) (j : Fin 3) : f (e j) t = origin.slot line 3 j (g t) :=
    (S.slot_powerMap origin line (fun _ => b) (f ∘ e) j t).symm
  have hv (t : S.X) : (joint 3).V.pointOrbitRank (g t) = (parameterClasses (values f t ∘ e)).ncard := by
    rw [rank_ordinary,show values (origin.slot line 3) (g t) = values f t ∘ e from
      funext fun j => congrArg coord (hh t j).symm]
  have hk := projection_dim h hf hi hp hd e he hh
  have hn := ((joint 3).V.domain_isGreatest (h.imageClosure Y)).2 ⟨g x,subset_closure ⟨x,hx,rfl⟩,rfl⟩
  rw [hv,he.rank,Nat.card_fin] at hn
  have hl : (joint 3).V.data.a (h.imageClosure Y) ≤ 3 :=
    ((joint 3).V.domain_mono (le_whole _)).trans_eq (standard_power_domain origin 3)
  refine Bound.lift h (bound_triple (C:=h.imageClosure Y) (by omega) (by omega)) ?_
  rintro Z _ ⟨v,hp,hv'⟩
  obtain ⟨t,ht,hm⟩ := (((joint 3).V.pullback h).domain_isGreatest Z).1
  have heq : (joint 3).V.pointOrbitRank (g t) = (joint 3).V.data.a (h.imageClosure Z) :=
    hm.trans ((joint 3).V.pullback_ranks h (power 3).smooth Z).2
  rw [←heq,hv]
  have hs : Pattern (f ∘ e) Z (v ∘ e) := ⟨fun i => hp.fixed (e i),fun i j => hp.curve (e i) (e j)⟩
  have ht' : (parameterClasses (values f t ∘ e)).ncard ≤ 1 := (hs.classes_le ht).trans hv'.rank
  exact_mod_cast ht'

end
end ZilberPink.Legendre.DisjointCusp
