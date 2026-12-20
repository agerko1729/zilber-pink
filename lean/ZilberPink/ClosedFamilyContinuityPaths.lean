import ZilberPink.ClosedFamilyContinuityWindow
import ZilberPink.ClosedFamilyContinuityRoute

/-! The comparison holds uniformly on a fixed path followed by any short path near its endpoint. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {P : Finset ℂ} {x y : punctured P} {S : Set (Path x x)} {V : Variation (model P) r}
    {l : ℕ} {u : Fin l → ℂ} {E : Type*} [TopologicalSpace E] {J : Mat r → E}

def NearReading (V : Variation (model P) r) (S : Set (Path x x)) (u : Fin l → ℂ)
    (γ : Path x y) (J : Mat r → E) : Prop :=
  ∀ O ∈ 𝓝 (J (along V γ)), ∃ R : ℝ, 0 < R ∧ ∀ᶠ v in 𝓝 u, ∀ (D : Finset ℂ), Finset.univ.image v = D →
    ∀ (W : Variation (model D) r) (b c : punctured D) (f : Path x x → Path b b), Transported V x S W b f →
      ∀ δ : Path b c, (∀ t, (δ t).val = (γ t).val) → ∀ d (η : Path c d),
        (∀ t, (η t).val ∈ Metric.closedBall y.val R) → J (along W (δ.trans η)) ∈ O

theorem nearReading_of_stable (hs : S.Finite) (hg : Generates S)
    (hi : Injective u) (he : Finset.univ.image u = P) (γ : Path x y) (hJ : StableReading V x J) :
    NearReading V S u γ J := by
  intro O hO
  obtain ⟨K,hK,hK',U,hU,hu⟩ := hJ (route γ) O hO
  obtain ⟨R,hR,hp,hr⟩ := route_near γ hU
  let C := K ∪ (Metric.closedBall y.val R ∪ (Set.range (fun t => (γ t).val) ∪ ⋃ σ ∈ S, Set.range (fun t => (σ t).val)))
  have hc : IsClosed C := hK.union (Metric.isClosed_closedBall.union
    ((isCompact_range (continuous_subtype_val.comp γ.continuous)).isClosed.union
      (hs.isClosed_biUnion fun σ _ => (isCompact_range (continuous_subtype_val.comp σ.continuous)).isClosed)))
  have hc' : C ⊆ punctured P := by
    refine union_subset hK' (union_subset hp (union_subset ?_ (iUnion₂_subset fun σ _ => ?_)))
    · rintro _ ⟨t,rfl⟩
      exact (γ t).property
    rintro _ ⟨t,rfl⟩
    exact (σ t).property
  have hq : ∀ i, u i ∉ C := fun i h => hc' h (by rw [←he];exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨R,hR,?_⟩
  filter_upwards [slide_avoiding hi hc hq] with v hv D hD W b c f hW δ hδ d η hη
  obtain ⟨m,hm,hm'⟩ := hv
  have him : m '' punctured P = punctured D := by
    rw [punctured,punctured,image_compl_eq m.bijective,← he,←hD,Finset.coe_image,Finset.coe_image,
      ← image_comp,show m ∘ u = v from funext hm]
  let T := planeEquiv m him
  have hγ (t) : T (γ t) = δ t := Subtype.ext ((hm' _ (Or.inr (Or.inr (Or.inl (mem_range_self t))))).trans (hδ t).symm)
  have hb : b = T x := by simpa using (hγ 0).symm
  have hc : c = T y := by simpa using (hγ 1).symm
  obtain ⟨p,rfl⟩ := T.surjective d
  subst b
  subst c
  let s : Samples V x := ⟨D,T,W,hW.2.1,hW.2.2.1,hW.2.2.2.1⟩
  have he : s.rep = V.integerPiMatrices (ClosedFamily.mark x) := by
    apply s.rep_eq_original V hg
    intro σ hσ
    have hh := hW.2.2.2.2.2 σ hσ
    have hσ' : σ.map T.continuous = f σ := Path.ext (funext fun t => Subtype.ext
      ((hm' _ (Or.inr (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨σ,hσ,mem_range_self t⟩))))).trans (hh.1 t).symm))
    rw [s.matrices_path]
    exact (congrArg (fun τ => W.loopMatrices (classicalLine D) _ (.fromPath (.mk τ))) hσ').trans hh.2
  let β : Path y p := (η.map T.symm.continuous).cast (T.symm_apply_apply y).symm (T.symm_apply_apply p).symm
  have hβ (t) : T (β t) = η t := T.apply_symm_apply _
  have hnear (t) : (β t).val ∈ Metric.closedBall y.val R := by
    have h : m (β t).val = (η t).val := congrArg Subtype.val (hβ t)
    have hh := m.injective (h.trans (hm' _ (Or.inr (Or.inl (hη t)))).symm)
    rw [hh]; exact hη t
  have hh := hu s he (fun _ h => hm' _ (Or.inl h)) _ (hr p β hnear)
  rw [s.frame_route] at hh
  have hh' : (γ.trans β).map T.continuous = δ.trans η := by
    rw [γ.map_trans,show γ.map T.continuous = δ from Path.ext (funext hγ),
      show β.map T.continuous = η from Path.ext (funext hβ)]
  change J (along W ((γ.trans β).map T.continuous)) ∈ O at hh
  rwa [hh'] at hh

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
