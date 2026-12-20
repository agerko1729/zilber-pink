import ZilberPink.EllipticFactorClassification
import ZilberPink.AffinePowerJoint
import ZilberPink.ArithmeticGainFinite

/-!
# Projecting a system of elliptic parameters

In a fiber of a coordinate projection only the classes missing from
the projection need representatives. All remaining coordinates have
finitely many choices when the representatives are fixed.
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

variable {I J : Type} [Finite I] [Finite J]

theorem exists_relative_representatives (u : I → ℂ) (e : J → I) :
    ∃ (k : ℕ) (v : Fin k → I), k + (parameterClasses (u ∘ e)).ncard ≤ (parameterClasses u).ncard ∧
      ∀ i, u i ∉ exceptional → (∃ j, PeriodMatch (u (e j)) (u i)) ∨
        ∃ j, PeriodMatch (u (v j)) (u i) := by
  classical
  let C := (fun i => {j | PeriodMatch (u (e i)) (u j)}) '' {i | u (e i) ∉ exceptional}
  have hc : C ⊆ parameterClasses u := by rintro _ ⟨i,hi,rfl⟩; exact ⟨e i,hi,rfl⟩
  have he : parameterClasses (u ∘ e) ⊆ (fun s => e ⁻¹' s) '' C := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,rfl⟩
  let R := parameterClasses u \ C
  have hh : (parameterClasses (u ∘ e)).ncard ≤ C.ncard :=
    (ncard_le_ncard he).trans (ncard_image_le (toFinite _))
  have hd : R.ncard + C.ncard = (parameterClasses u).ncard := ncard_diff_add_ncard_of_subset hc
  letI : Fintype R := Fintype.ofFinite R
  let g : R ≃ Fin R.ncard := (Fintype.equivFin R).trans
    (finCongr (by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]))
  choose v _ hv using (show ∀ c : R, ∃ i, u i ∉ exceptional ∧
    {j | PeriodMatch (u i) (u j)} = c.val from fun c => c.property.1)
  refine ⟨R.ncard,v ∘ g.symm,by omega,fun i hi => ?_⟩
  by_cases h : {j | PeriodMatch (u i) (u j)} ∈ C
  · obtain ⟨j,_,hj⟩ := h
    exact Or.inl ⟨j,(same_class_iff (periods u) _ _).mp hj⟩
  let c : R := ⟨{j | PeriodMatch (u i) (u j)},⟨i,hi,rfl⟩,h⟩
  refine Or.inr ⟨g c,?_⟩
  rw [Function.comp_apply,g.symm_apply_apply]
  exact (same_class_iff (periods u) _ _).mp (hv c)

variable {S D : ModelObj} {f : I → S.X → Space twice} {g : J → D.X → Space twice}
    {π : S.X → D.X} (hπ : S.M.RegularInCharts D.M π) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (fun x => (π x,values f x))) (e : J → I)
    (he : ∀ x j, f (e j) x = g j (π x))

include hπ hf hi he in
theorem Pattern.projection_dimension {Y : Subvariety S.X} {u : I → ℂ} (h : Pattern f Y u) :
    sdim Y - sdim (hπ.imageClosure Y) ≤
      ((parameterClasses u).ncard : ℤ) - (parameterClasses (u ∘ e)).ncard := by
  letI := S.M.t1
  letI := S.M.noetherian
  obtain ⟨k,v,hk,hv⟩ := exists_relative_representatives u e
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  obtain ⟨C,hC,hxC⟩ := exists_maximal_inside (hπ.closed_fiberIn Y (π x))
    (show (point x : Set S.X) ⊆ ProjectiveModel.fiberIn π Y (π x) from singleton_subset_iff.mpr ⟨hx,rfl⟩)
  let O := ModelObj.origin
  let b := Classical.arbitrary O.X
  let F := S.powerMap O line (fun _ => b) (f ∘ v)
  let A := ProjectiveModel.fiberIn F C (F x)
  have hz (z : S.X) (h : z ∈ A) : z ∈ (Y : Set S.X) ∧ π z = π x := hC.1 h.1
  have hj (j : Fin k) (z : S.X) (h : z ∈ A) : f (v j) z = f (v j) x :=
    (S.slot_powerMap O line _ (f ∘ v) j z).symm.trans
      ((congrArg (O.slot line k j) h.2).trans (S.slot_powerMap O line _ (f ∘ v) j x))
  have ht (i : I) : ((fun z => values f z i) '' A).Finite := by
    by_cases hc : u i ∈ exceptional
    · exact (finite_singleton (u i)).subset (by
        rintro _ ⟨z,h₁,rfl⟩
        exact h.fixed i hc z (hz z h₁).1)
    have hr : ∃ j, PeriodMatch (u j) (u i) ∧ ∀ z ∈ A, f j z = f j x := by
      rcases hv i hc with ⟨j,hj'⟩ | ⟨j,hj'⟩
      · exact ⟨e j,hj',fun z h₁ => by rw [he z j,he x j,(hz z h₁).2]⟩
      exact ⟨v j,hj',hj j⟩
    obtain ⟨j,hm,hj'⟩ := hr
    obtain ⟨G,hG,hr⟩ := h.curve _ _ hm
    apply ((G.finite_slice hG 0 (coord (f j x))).image (fun y => coord y.snd)).subset
    rintro _ ⟨z,h₁,rfl⟩
    exact ⟨edge f j i z,⟨hr z (hz z h₁).1,congrArg coord (hj' z h₁)⟩,rfl⟩
  have ht' : A.Finite := (((finite_singleton (π x)).prod (Set.Finite.pi' ht)).preimage hi.injOn).subset
    (fun z h₁ => ⟨(hz z h₁).2,fun i => ⟨z,h₁,rfl⟩⟩)
  have hs := S.dim_le_of_finite_fiber (O.power line k)
    (S.regular_powerMap O line (S.M.regular_const O.M b) (fun i => hf (v i)))
    (show x ∈ (C : Set S.X) from hxC rfl) ht'
  rw [O.dim_power,show sdim (whole O.X) = 0 from ModelObj.origin_dimension,
    show sdim (whole line.X) = 1 from sdim_whole twice,mul_one,zero_add] at hs
  have h' := hπ.fiber_dim hC
  omega

variable {W : WeightedVariation S.M 1} {V : WeightedVariation D.M 1}
    (A : Parameters W (values f)) (B : Parameters V (values g))
include hπ hf hi he A B

theorem Parameters.projection_defect (Y : Subvariety S.X) :
    V.V.data.e (hπ.imageClosure Y) ≤ W.V.data.e Y := by
  obtain ⟨x,_,h,hh⟩ := A.domain_pattern hf Y
  have hd := h.projection_dimension hπ hf hi e he
  let u := values f x
  have h' : Pattern (f ∘ e) Y (u ∘ e) :=
    ⟨fun i => h.fixed (e i),fun i j => h.curve (e i) (e j)⟩
  obtain ⟨y,hy,hmax⟩ := ((V.V.pullback hπ).domain_isGreatest Y).1
  have ht : V.V.pointOrbitRank (π y) = V.V.data.a (hπ.imageClosure Y) :=
    hmax.trans (V.V.pullback_ranks hπ D.smooth Y).2
  have hu : values (f ∘ e) y = values g (π y) := funext (fun j => congrArg coord (he y j))
  have ha := h'.classes_le hy
  rw [hu] at ha
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim,← ht,B.rank,hh]
  change (parameterClasses (values g (π y))).ncard ≤ (parameterClasses (values f x ∘ e)).ncard at ha
  omega

end
end ZilberPink.Legendre.Factors
