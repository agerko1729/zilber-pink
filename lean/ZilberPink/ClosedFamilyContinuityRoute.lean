import ZilberPink.ClosedFamilyLoops

/-! Reading a period by reverse transport along an actual path, with a freely varying short final segment. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover AffineLine Fuchsian.Infinitesimal

variable {P : Finset ℂ} {x y b : punctured P}

def route (γ : Path x y) : Surface x := ⟨classicalLine P y,.mk (γ.map (classicalLine P).continuous)⟩

def along (V : Variation (model P) r) (γ : Path x y) := V.weilFrame (route γ)

theorem along_eq (V : Variation (model P) r) (γ : Path x y) :
    along V γ = (V.transportedFrame (γ.map (classicalLine P).continuous).symm).val := by
  change (V.backChange (route γ)).l * _ = (V.transportChange _).l * _
  rw [Variation.backChange,route,V.arcChange_mk,←V.transportChange_symm]
  rfl

theorem Sample.frame_route (s : Sample x w a Q) (γ : Path x y) :
    s.frame (route γ) = along s.V (γ.map s.e.continuous) := rfl

theorem route_trans (γ : Path x y) (δ : Path y b) :
    route (γ.trans δ) = PathCover.extend (route γ) (δ.map (classicalLine P).continuous) := by
  unfold route
  rw [γ.map_trans]
  rfl

theorem along_refl (V : Variation (model P) r) (γ : Path x y) : along V (γ.trans (.refl y)) = along V γ := by
  have he : route (γ.trans (.refl y)) = route γ := by
    rw [route_trans]
    exact congrArg (PathCover.Total.mk _) (Path.Homotopic.Quotient.trans_refl (route γ).path)
  rw [along,he]
  rfl

theorem route_near (γ : Path x y) {U : Set (Surface x)} (hU : U ∈ 𝓝 (route γ)) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall y.val R ⊆ punctured P ∧ ∀ b (δ : Path y b),
      (∀ t, (δ t).val ∈ Metric.closedBall y.val R) → route (γ.trans δ) ∈ U := by
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨D,hd,hy,he⟩ := ho _ hx
  have hn : classicalLine P ⁻¹' D ∈ 𝓝 y := (hd.preimage (classicalLine P).continuous).mem_nhds hy
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_punctured P).isOpenMap_subtype_val.image_mem_nhds hn)
  refine ⟨R,hR,fun _ hz => ?_,fun b δ hδ => ?_⟩
  · obtain ⟨v,_,rfl⟩ := h hz
    exact v.property
  rw [route_trans]
  apply hW (he _ _ ?_)
  rintro _ ⟨t,rfl⟩
  obtain ⟨v,hv,h'⟩ := h (hδ t)
  rwa [Subtype.ext h'] at hv

theorem Sample.rep_eq_original (s : Sample x w a Q) (V : Variation (model P) r)
    {S : Set (Path x x)} (hS : Generates S)
    (he : ∀ γ ∈ S, s.matrices (.fromPath (.mk γ)) = V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))) :
    s.rep = V.integerPiMatrices (mark x) := by
  apply MonoidHom.ext
  intro g
  obtain ⟨u,rfl⟩ := onto_classical g
  apply Matrix.map_injective (f:=Int.castRingHom ℂ) Int.cast_injective
  refine (s.cast u).trans (Eq.trans ?_ (cast_classical V u).symm)
  have hu : u ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [hS]; trivial
  induction hu using Submonoid.closure_induction with
  | mem _ h => obtain ⟨γ,hγ,rfl⟩ := h; exact he γ hγ
  | one => rw [map_one,map_one]
  | mul _ _ _ _ h h' => rw [map_mul,map_mul,h,h']

end
end ZilberPink.Coordinates.ClosedFamily
