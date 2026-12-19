import ZilberPink.AVSCoordinates
import ZilberPink.YASpan
import ZilberPink.YPMonodromy

/-!
# The exact integral span of based loops

Use the representation of the fundamental group on the original
lattice. The square subsystem may have a larger lattice. Its
integral retraction embeds the order without saturating it.
-/

namespace ZilberPink.Coordinates.Variation

open Set Arithmetic

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X)

private theorem integral_pi_exists :
    ∃ R : FundamentalGroup M.Points (M.point z) →* Square ℤ r,
      ∀ a, (R a).map (Int.castRingHom ℂ) = V.piMatrices (M.point z) a := by
  let x := M.point z
  have he (a : FundamentalGroup M.Points x) : ∃ T : Square ℤ r, T.map (Int.castRingHom ℂ) = V.piMatrices x a := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    exact ⟨LinearMap.toMatrix' (V.latticeTransport γ).toLinearMap,rfl⟩
  choose R hR using he
  have hi : Function.Injective (fun A : Square ℤ r => A.map (Int.castRingHom ℂ)) :=
    fun _ _ h => Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)
  refine ⟨{toFun := R, map_one' := ?_, map_mul' := ?_},hR⟩
  · apply hi
    change (R 1).map _ = (1 : Square ℤ r).map _
    rw [hR,map_one,Matrix.map_one _ (map_zero _) (map_one _)]
  · intro a b
    apply hi
    change (R (a*b)).map _ = (R a * R b).map _
    rw [hR,map_mul,Matrix.map_mul,hR,hR]

noncomputable def integerPiMatrices : FundamentalGroup M.Points (M.point z) →* Square ℤ r :=
  (V.integral_pi_exists z).choose

theorem integerPiMatrices_cast (a : FundamentalGroup M.Points (M.point z)) :
    (V.integerPiMatrices z a).map (Int.castRingHom ℂ) = V.piMatrices (M.point z) a :=
  (V.integral_pi_exists z).choose_spec a

noncomputable abbrev loopOrder := Trace.order (V.integerPiMatrices z)

noncomputable def loopOrderCast : V.loopOrder z →+* Mat r :=
  (Int.castRingHom ℂ).mapMatrix.comp (V.loopOrder z).val.toRingHom

theorem loopOrderCast_rep (a : FundamentalGroup M.Points (M.point z)) :
    V.loopOrderCast z (Trace.orderRep (V.integerPiMatrices z) a) = V.piMatrices (M.point z) a :=
  V.integerPiMatrices_cast z a

theorem loopOrderCast_mem (u : V.loopOrder z) : V.loopOrderCast z u ∈ V.loopSpan z := by
  have hu : u ∈ Submodule.span ℤ (range (Trace.orderRep (V.integerPiMatrices z))) := by
    rw [Trace.orderRep_spans]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,rfl⟩ := hu
    rw [V.loopOrderCast_rep]
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    exact V.loop_mem_span z γ
  | zero => rw [map_zero]; exact (V.loopSpan z).zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact (V.loopSpan z).add_mem hu hv
  | smul c u _ hu => rw [map_zsmul]; exact (V.loopSpan z).toAddSubgroup.zsmul_mem hu c

namespace SquareSpan

variable [IrreducibleSpace X] {V z} {hs : M.Smooth} (D : V.SquareSpan z hs)

noncomputable def orderEncode : V.loopOrder z →ₗ[ℤ] (Fin D.s → ℤ) where
  toFun x := D.encodeInt x.val
  map_add' x y := by
    have h := congrArg D.encode (map_add (V.loopOrderCast z) x y)
    rw [map_add D.encode] at h
    change D.encodeField ℂ ((x+y).val.map (Int.castRingHom ℂ)) =
      D.encodeField ℂ (x.val.map (Int.castRingHom ℂ)) + D.encodeField ℂ (y.val.map (Int.castRingHom ℂ)) at h
    simp only [D.encodeField_cast] at h
    funext i
    apply Int.cast_injective (α := ℂ)
    simpa only [Pi.add_apply,Int.cast_add] using congrFun h i
  map_smul' c x := by
    have h := congrArg D.encode (map_zsmul (V.loopOrderCast z) c x)
    rw [map_zsmul D.encode] at h
    change D.encodeField ℂ ((c • x).val.map (Int.castRingHom ℂ)) =
      c • D.encodeField ℂ (x.val.map (Int.castRingHom ℂ)) at h
    simp only [D.encodeField_cast] at h
    funext i
    apply Int.cast_injective (α := ℂ)
    simpa only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Int.cast_mul,zsmul_eq_mul] using congrFun h i

theorem orderEncode_cast (u : V.loopOrder z) :
    D.encode (V.loopOrderCast z u) = (fun i => (D.orderEncode u i : ℂ)) := D.encodeField_cast ℂ u.val

theorem orderEncode_injective : Function.Injective D.orderEncode := by
  intro u v h
  apply Subtype.ext
  exact (D.decodeInt_encodeInt (V.loopOrderCast_mem z u)).symm.trans
    ((congrArg D.decodeInt h).trans (D.decodeInt_encodeInt (V.loopOrderCast_mem z v)))

end SquareSpan
end ZilberPink.Coordinates.Variation
