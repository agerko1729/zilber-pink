import ZilberPink.MOTransport
import ZilberPink.AVAdjoint

/-!
# Transport in integral subsystems

A matrix intertwining transitions intertwines transports
along every path. On endomorphisms this gives conjugation
in the ambient lattice. Re-marking at a reference point
leaves every loop transport at that point unchanged.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {x y : X}

theorem intertwine_transport_of_transition (A : Matrix (Fin r) (Fin s) ℂ)
    (h : ∀ i j z (hi : z ∈ V.patch i) (hj : z ∈ V.patch j) (hu : z ∈ W.patch i) (hv : z ∈ W.patch j),
      A * (W.transition hu hv).l = (V.transition hi hj).l * A) (γ : Path (M.point x) (M.point y)) :
    A * (W.transportChange γ).l = (V.transportChange γ).l * A := by
  let K := fun t : I => ((V.transportAlong γ t)⁻¹).l * A * (W.transportAlong γ t).l
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [V.transportAlong_near γ t, W.transportAlong_near γ t] with u hv hw
    obtain ⟨hv, he⟩ := hv
    obtain ⟨hw, hf⟩ := hw
    have hh := h _ _ _ hv (V.covers _) hw (W.covers _)
    change V.transition hv _ * V.transportAlong γ u = V.transportAlong γ t at he
    change W.transition hw _ * W.transportAlong γ u = W.transportAlong γ t at hf
    unfold K
    rw [← he, ← hf, mul_inv_rev, RationalChange.mul_l, RationalChange.mul_l]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A, hh, Matrix.mul_assoc, ← Matrix.mul_assoc ((V.transition hv _)⁻¹).l,
      ← RationalChange.mul_l, inv_mul_cancel, RationalChange.one_l, Matrix.one_mul]
  have h₀ (k : ℕ) : RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin k → ℤ)) = 1 := by
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have he : (V.transportChange γ).v * A * (W.transportChange γ).l = A := by
    simpa only [K, transportAlong_one, transportAlong_zero, h₀, inv_one, RationalChange.inv_l, RationalChange.one_l,
      show (1 : RationalChange r).v = 1 from rfl, Matrix.one_mul, Matrix.mul_one] using
      hc.apply_eq_of_preconnectedSpace 1 0
  calc
    A * (W.transportChange γ).l = (V.transportChange γ).l * ((V.transportChange γ).v * A * (W.transportChange γ).l) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (V.transportChange γ).lv, Matrix.one_mul]
    _ = _ := by rw [he]

theorem Subsystem.intertwine_transport {E : IntegralEmbedding r s} (D : V.Subsystem E)
    (γ : Path (M.point x) (M.point y)) :
    E.A * (D.variation.transportChange γ).l = (V.transportChange γ).l * E.A :=
  intertwine_transport_of_transition (V := V) (W := D.variation) E.A
    (fun _ _ _ hi hj _ _ => D.intertwine_change hi hj) γ

theorem Subsystem.end_transport {E : IntegralEmbedding (r * r) s} (D : V.endomorphisms.Subsystem E)
    (γ : Path (M.point x) (M.point y)) (v : Vec s) :
    EndHodge.unpack (E.A.mulVec ((D.variation.transportChange γ).l.mulVec v)) =
      (V.transportChange γ).act (EndHodge.unpack (E.A.mulVec v)) := by
  rw [Matrix.mulVec_mulVec, D.intertwine_transport γ, V.end_transport, ← Matrix.mulVec_mulVec,
    EndHodge.action, EndHodge.unpack_mulVec, Matrix.inv_eq_right_inv (V.transportChange γ).lv]
  rfl

variable [IrreducibleSpace X] (V : Variation M r) (hs : M.Smooth) (z : X)

@[simp] theorem based_loop (γ : Path (M.point z) (M.point z)) :
    (V.based hs z).transportChange γ = V.transportChange γ := by
  rw [based, (V.originalLattice z).transportChange hs, ReferenceLattice.marking_self,
    show (V.originalLattice z).e = 1 from rfl, one_mul, inv_one, mul_one]

@[simp] theorem based_monodromyGroup : (V.based hs z).monodromyGroup z = V.monodromyGroup z := by
  ext e
  change (∃ γ, (V.based hs z).transportChange γ = e) ↔ ∃ γ, V.transportChange γ = e
  simp only [V.based_loop]

end ZilberPink.Coordinates.Variation
