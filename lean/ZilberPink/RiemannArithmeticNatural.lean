import ZilberPink.RiemannArithmeticMap
import ZilberPink.RiemannArithmeticLoops
import ZilberPink.ParameterClopenCover

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

variable {M : Model P n} {N : Model P m} {z : punctured P}

def Arrow.layer (H : Arrow M N) (y : M.layer z) : N.layer z :=
  ⟨H.map y.val,(H.proj _).trans y.property⟩

theorem Arrow.natural (H : Arrow M N) (a : Completed z) (y : M.layer z) :
    H.layer (M.turn z a y) = N.turn z a (H.layer y) := by
  refine closure_minimal ?_ (isClosed_eq
    ((continuous_of_discreteTopology (f := H.layer)).comp (M.continuous_turn z y))
    (N.continuous_turn z (H.layer y))) (Trace.dense_eta (Loops z) a)
  rintro _ ⟨g,rfl⟩
  change H.layer (M.turn z (Trace.eta _ g) y) = N.turn z (Trace.eta _ g) (H.layer y)
  rw [M.turn_eta,N.turn_eta]
  exact Subtype.ext (monodromy_natural M.S.cover N.S.cover H.continuous H.proj g.toPath y)

private theorem range_iff (u : M.Ω) (hu : M.π u = z) (g : Loops z) :
    g ∈ (FundamentalGroup.mapOfEq ⟨M.π,M.S.cover.continuous⟩ hu).range ↔
      M.permutes z g ⟨u,hu⟩ = ⟨u,hu⟩ := by
  subst z
  have he : FundamentalGroup.mapOfEq ⟨M.π,M.S.cover.continuous⟩ (rfl : M.π u = M.π u) =
      FundamentalGroup.map ⟨M.π,M.S.cover.continuous⟩ u := by
    apply MonoidHom.ext
    intro w
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective w.toPath
    change FundamentalGroup.fromPath (.mk γ) = w at hγ
    rw [← hγ,FundamentalGroup.mapOfEq_apply]
    rfl
  rw [he,range_stabilizer]
  rfl

theorem Arrow.exists_of_loop_le [PathConnectedSpace M.Ω] (u : M.layer z) (v : N.layer z)
    (h : ∀ a, M.permutes z a u = u → N.permutes z a v = v) :
    ∃ H : Arrow M N, H.layer u = v := by
  letI := (isOpen_punctured P).locPathConnectedSpace
  letI := Energy.Characters.Equation.path_local M.S.cover.isLocalHomeomorph
  obtain ⟨u,hu⟩ := u
  obtain ⟨v,hv⟩ := v
  change M.π u = z at hu
  change N.π v = z at hv
  subst z
  let f : C(M.Ω,punctured P) := ⟨M.π,M.S.cover.continuous⟩
  have he : (FundamentalGroup.map f u).range ≤ (FundamentalGroup.mapOfEq ⟨N.π,N.S.cover.continuous⟩ hv).range := by
    intro a ha
    apply (range_iff _ hv a).mpr
    apply h
    change a ∈ (FundamentalGroup.map ⟨M.π,M.S.cover.continuous⟩ u).range at ha
    rw [range_stabilizer] at ha
    exact ha
  obtain ⟨H,⟨hH,hp⟩,_⟩ := N.S.cover.existsUnique_continuousMap_lifts_of_range_le (f := f) hv he
  exact ⟨⟨H,H.continuous,congrFun hp⟩,Subtype.ext hH⟩

namespace Model.Conjugate

variable {σ : ℂ ≃+* ℂ} {M' : Model P n} (h : M.Conjugate σ M') (hz : σ z.val = z.val)

def lift (u : M.layer z) : M'.layer z := ⟨h.map u.val,Subtype.ext (by rw [h.proj,u.property,hz])⟩

theorem lift_injective : Injective (h.lift hz) :=
  fun _ _ hh => Subtype.ext (h.equiv.injective (congrArg Subtype.val hh))

theorem lift_surjective : Surjective (h.lift hz) := by
  intro u
  have ht : σ.symm z.val = z.val := σ.injective ((σ.apply_symm_apply _).trans hz.symm)
  exact ⟨h.symm.lift ht u,Subtype.ext (h.map_symm _)⟩

theorem lift_natural (H : Arrow M N) {N' : Model P m} (k : N.Conjugate σ N') (y : M.layer z) :
    (H.conjugate h k).layer (h.lift hz y) = k.lift hz (H.layer y) :=
  Subtype.ext (H.conjugate_map h k y.val)

end Model.Conjugate

end
end ZilberPink.RiemannCover
