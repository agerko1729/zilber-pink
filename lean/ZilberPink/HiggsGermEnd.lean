import ZilberPink.HiggsGermGlobal
import ZilberPink.AREndHodge
import ZilberPink.CorrespondenceRankSchur
import ZilberPink.MOTransport

/-!
# Vanishing in nonzero degrees of the graded endomorphism bundle

Full Lie monodromy or irreducible ordinary complex
monodromy suffices. The latter case uses Schur's lemma.
-/

namespace ZilberPink.Coordinates

open Set Matrix EndHodge
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth} {V : Variation M r} {z : X}

theorem Variation.FullMonodromyLie.endomorphisms (h : V.FullMonodromyLie hs z) :
    V.endomorphisms.FullMonodromyLie hs z := by
  apply (V.endomorphisms.fullMonodromyLie_iff_torus hs z).mpr
  intro x
  have hG := V.rational_algebraicMonodromy x
  have he : MapsTo action (V.algebraicMonodromy x) (V.endomorphisms.algebraicMonodromy x) := by
    refine (V.endomorphisms.rational_algebraicMonodromy x).mapsTo_frameClosure
      (regularHom hG).regular (by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero)
      (fun _ ht => action_det_ne ht.1) ?_
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    rw [← V.end_transport γ]
    exact mem_matrixClosure _ ⟨γ,rfl⟩
  rw [hodgeTorus_eq_range _ _ _ (V.endomorphisms.polarized x x (V.covers x)).basis]
  rintro _ ⟨t,rfl⟩
  change torusOperator V.endomorphisms.weight V.endomorphisms.label (V.endomorphisms.H x x) t.val ∈ _
  rw [V.endomorphisms_torusOperator (V.covers x) t.property]
  exact he (h.torus_le_at x (torusOperator_mem _ _ _ (V.polarized x x (V.covers x)).basis t.property))

namespace HiggsGerm

open AffineLine

variable {P : Finset ℂ} {W : Variation (model P) r} {x : Space P}

def EndVanishing (W : Variation (model P) r) : Prop :=
  ∀ p : ℤ, p ≠ 0 → ∀ f, Field W.endomorphisms p f → Subpower P (size W.endomorphisms p f) → f = 0

theorem endVanishing_of_full (h : W.FullMonodromyLie (smooth P) x) : EndVanishing W :=
  fun _ hp _ hf hs => hf.vanish hs rfl h.endomorphisms hp

theorem endVanishing_of_irreducible (hi : Scott.Irreducible (W.piMatrices ((model P).point x))) :
    EndVanishing W := by
  intro p hp f hf hs
  by_cases hr : r = 0
  · subst r
    exact funext fun _ => funext fun i => Fin.elim0 i
  letI : NeZero r := ⟨hr⟩
  have he : ∀ g, unpack (f x) * W.piMatrices ((model P).point x) g =
      W.piMatrices ((model P).point x) g * unpack (f x) := by
    intro g
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    let e := W.transportChange γ
    change unpack (f x) * e.l = e.l * unpack (f x)
    have h := congrArg unpack (hf.transport hs γ)
    rw [W.end_transport,action,unpack_mulVec,inv_eq_right_inv e.lv] at h
    exact ((e.act_eq_self_iff_commute _).mp h).eq
  obtain ⟨c,hc⟩ := scalar_of_irreducible_commutant hi _ he
  have h₀ : f x = 0 := by
    by_contra hn
    apply hp
    apply torus_character_injective
    intro t ht
    let B := torusOperator W.weight W.label (W.H x x) t
    have hd := (W.polarized x x (W.covers x)).basis
    have hB : B.det ≠ 0 := torus_invertible _ _ _ hd (torusOperator_mem _ _ _ hd ht)
    have hk : (action B).mulVec (f x) = f x := by
      apply (unpackEquiv r).injective
      change unpack ((action B).mulVec (f x)) = unpack (f x)
      rw [action,unpack_mulVec,hc,mul_smul_comm,mul_one,smul_mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]
    have hh := (weightZero_piece_iff (W.endomorphisms.polarized _ _ (W.covers x)).basis p (f x)).mp (hf.pure x) t ht
    rw [← W.endomorphisms_weight,W.endomorphisms_torusOperator (W.covers x) ht,hk] at hh
    apply smul_left_injective ℂ hn
    simpa using hh.symm
  letI := (model P).pathConnected_points
  funext y
  have h := hf.transport hs (PathConnectedSpace.somePath ((model P).point x) ((model P).point y))
  simpa [h₀] using h.symm

end HiggsGerm
end
end ZilberPink.Coordinates
