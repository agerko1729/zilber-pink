import ZilberPink.FrickeIdealArithmetic
import ZilberPink.RationalCurves.Monodromy
import ZilberPink.YRMoving

/-!
# Reading simple adjoint factors from their characters

The Killing pairing distinguishes the characters of two distinct simple
ideal summands of ordinary monodromy. No rationality of the summands
is assumed.
-/

namespace ZilberPink.Fuchsian.FrickeIdeal
open Matrix Coordinates Module Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

local notation "ad" => D.E.adjointMap ℂ
local notation "W" => D.moving.variation

/-- A functional constant on the loop matrices cannot detect the
Killing pairing on more than a one-dimensional subspace. -/
theorem pairing_nonconstant (U : Submodule ℂ (Vec D.s)) (hd : 1 < finrank ℂ U)
    (F : Mat D.s →ₗ[ℂ] ℂ) (hF : ∀ v ∈ U, ∀ w, F (ad v * ad w) = D.E.killing ℂ v w) (c : ℂ) :
    ∃ g ∈ (W).monodromyGroup z, F g.l ≠ c := by
  by_contra! h
  have hm (v) : ad v ∈ (W).loopSpan z :=
    lie_subset_submodule ((W).algebraicMonodromy_le_loopSpan z) (D.adjointMap_mem_monodromyLie v)
  have he (g : RationalChange D.s) (hg : g ∈ (W).monodromyGroup z) (A : Mat D.s) (ha : A ∈ (W).loopSpan z) :
      F (A*g.l) = F A := by
    induction ha using Submodule.span_induction with
    | mem _ ht =>
      obtain ⟨e, he, rfl⟩ := ht
      exact (h (e*g) (((W).monodromyGroup z).mul_mem he hg)).trans (h e he).symm
    | zero => rw [zero_mul]
    | add _ _ _ _ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂]
    | smul _ _ _ h' => rw [smul_mul_assoc, map_smul, map_smul, h']
  let L := F.comp ((D.E.adjointMap ℂ).comp U.subtype)
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro v hv
    apply Subtype.ext
    refine (D.nondegenerate_killing ℂ).1 v.val fun w => ?_
    rw [← hF _ v.property]
    have hz (B : Mat D.s) (hb : B ∈ (W).loopSpan z) : F (ad v.val * B) = 0 := by
      induction hb using Submodule.span_induction with
      | mem _ ht =>
        obtain ⟨g, hg, rfl⟩ := ht
        exact (he g hg _ (hm _)).trans hv
      | zero => rw [mul_zero, map_zero]
      | add _ _ _ _ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
      | smul _ _ _ h' => rw [mul_smul_comm, map_smul, h', smul_zero]
    exact hz _ (hm w)))
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_self] at hh
  exact hd.not_ge hh

end
end ZilberPink.Fuchsian.FrickeIdeal

/-!
## Separating the characters of distinct simple adjoint blocks
-/

namespace ZilberPink.Fuchsian.FrickeIdeal
open Matrix Coordinates Module Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {I J : LieIdeal ℂ (D.movingLie ℂ)}

local notation "ad" => D.E.adjointMap ℂ

theorem killing_frame (hd : finrank ℂ (D.idealCoordinates J) = 3) :
    ∃ E : ComplexEmbedding D.s 3, E.space = D.idealCoordinates J ∧ Adapted (D.E.killing ℂ) E := by
  haveI := D.isKilling_movingLie ℂ
  have hs' : (D.E.killing ℂ).IsSymm := ⟨fun v w => trace_mul_comm (ad v) (ad w)⟩
  rw [← hd]
  refine exists_embedding hs' _ fun v hv h => ?_
  have hk : D.movingLieEquiv ℂ v ∈ J.killingCompl := by
    apply J.mem_killingCompl.mpr
    intro u hu
    obtain ⟨w, rfl⟩ := (D.movingLieEquiv ℂ).surjective u
    rw [← D.killing_eq, hs'.eq, h w hu]
  have he : D.movingLieEquiv ℂ v ∈ J ⊓ J.killingCompl := ⟨hv, hk⟩
  rw [J.isCompl_killingCompl.inf_eq_bot, LieSubmodule.mem_bot] at he
  exact (D.movingLieEquiv ℂ).injective (he.trans (map_zero _).symm)

def blockTrace {n k : ℕ} (E : ComplexEmbedding n k) : Mat n →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin k) ℂ ℂ).comp E.l

private theorem blockTrace_eq {n k : ℕ} (E : ComplexEmbedding n k) (T : Mat n) :
    blockTrace E T = (E.A * E.L * T).trace := by
  change (E.L * T * E.A).trace = _
  rw [trace_mul_comm, Matrix.mul_assoc]

theorem block_pairing {k : ℕ} {E : ComplexEmbedding D.s k} (h : E.space = D.idealCoordinates J)
    {v : Vec D.s} (hv : v ∈ D.idealCoordinates J) (w : Vec D.s) :
    blockTrace E (ad v * ad w) = D.E.killing ℂ v w := by
  have he : E.A * E.L * ad v = ad v := by
    refine Matrix.ext_iff_mulVec.mpr fun t => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    apply E.project
    rw [h]
    change D.movingLieEquiv ℂ ((ad v).mulVec t) ∈ J
    rw [D.E.adjoint_mulVec, D.movingLieEquiv_br]
    exact lie_mem_left ℂ _ J _ _ hv
  rw [blockTrace_eq, ←mul_assoc, he, D.E.killing_apply]

theorem block_pairing_disjoint {k : ℕ} {E : ComplexEmbedding D.s k} (h : E.space = D.idealCoordinates J)
    (hIJ : Disjoint I J) {v : Vec D.s} (hv : v ∈ D.idealCoordinates I) (w : Vec D.s) :
    blockTrace E (ad v * ad w) = 0 := by
  have he : (ad v * ad w) * E.A = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun u => ?_
    rw [zero_mulVec, ←mulVec_mulVec, ←mulVec_mulVec]
    apply (D.movingLieEquiv ℂ).injective
    simp only [D.E.adjoint_mulVec, D.movingLieEquiv_br, map_zero]
    have ht : D.movingLieEquiv ℂ (E.A.mulVec u) ∈ J := h.le (E.mem_space u)
    have hm : ⁅D.movingLieEquiv ℂ v, ⁅D.movingLieEquiv ℂ w, D.movingLieEquiv ℂ (E.A.mulVec u)⁆⁆ ∈ I ⊓ J :=
      ⟨lie_mem_left ℂ _ I _ _ hv, J.lie_mem (J.lie_mem ht)⟩
    rwa [hIJ.eq_bot, LieSubmodule.mem_bot] at hm
  change (E.L * (ad v * ad w) * E.A).trace = _
  rw [Matrix.mul_assoc, he, Matrix.mul_zero, trace_zero]

end
end ZilberPink.Fuchsian.FrickeIdeal

/-!
## The action in a Killing frame of a monodromy ideal
-/

namespace ZilberPink.Fuchsian.FrickeIdeal
open Matrix Coordinates Module Set
noncomputable section
theorem unipotent_block {m k : ℕ} (E : ComplexEmbedding m k) {T : Mat m}
    (hp : E.Preserves T) (hu : IsNilpotent (T-1)) : IsNilpotent (E.l T - 1) := by
  have hh : E.Preserves (T-1) := by
    rw [ComplexEmbedding.preserves_iff] at hp ⊢
    intro v hv
    rw [sub_mulVec, one_mulVec]
    exact E.space.sub_mem (hp hv) hv
  have eq (n : ℕ) : E.l ((T-1)^n) = (E.l T - 1)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, E.l_mul _ hh, ih, map_sub, E.l_one, pow_succ]
  obtain ⟨n, hn⟩ := hu
  exact ⟨n, by rw [←eq, hn, map_zero]⟩
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)
variable {G : Type*} [Group G]
    (ρ : G →* RationalChange D.s) (he : ρ.range = D.moving.variation.monodromyGroup z)
structure CharacterFrame (J : LieIdeal ℂ (D.movingLie ℂ)) where
  E : ComplexEmbedding D.s 3
  space : E.space = D.idealCoordinates J
  preserves : ∀ g, E.Preserves (ρ g).l
  τ : G →* Mat 3
  atLoop : ∀ g, τ g = E.l (ρ g).l
  ortho : ∀ g, (τ g).transpose * τ g = 1
  varies : ∃ g, (τ g).trace ≠ 3
include he in
theorem exists_characterFrame (J : LieIdeal ℂ (D.movingLie ℂ))
    (hi : ∀ g : G, MapsTo (ρ g).l.mulVec (D.idealCoordinates J) (D.idealCoordinates J))
    (hd : finrank ℂ (D.idealCoordinates J) = 3) : Nonempty (CharacterFrame D ρ J) := by
  obtain ⟨E, hE, hA⟩ := killing_frame D hd
  have hm (g : G) : ρ g ∈ D.moving.variation.monodromyGroup z := he ▸ ⟨g, rfl⟩
  have hp (g : G) : E.Preserves (ρ g).l := by
    rw [ComplexEmbedding.preserves_iff, hE]
    exact hi g
  let τ : G →* Mat 3 :=
    { toFun := fun g => E.l (ρ g).l
      map_one' := by rw [map_one]; exact E.l_one
      map_mul' g h := by rw [map_mul, RationalChange.mul_l, E.l_mul _ (hp h)] }
  have ho (g) : (τ g).transpose * τ g = 1 :=
    hA.orthogonal (hp g) (GroupRigidity.killing_invariant D
      (GroupRigidity.monodromy_preserves_bracket D z (mem_matrixClosure _ (hm g))))
  refine ⟨E, hE, hp, τ, fun _ => rfl, ho, ?_⟩
  obtain ⟨g, hk, hn⟩ := pairing_nonconstant D _ (by rw [hd]; decide) (blockTrace E)
    (fun _ hv => block_pairing D hE hv) 3
  obtain ⟨x, rfl⟩ := he.symm ▸ hk
  exact ⟨x, hn⟩
variable {D ρ} {I J : LieIdeal ℂ (D.movingLie ℂ)}
theorem CharacterFrame.one (A : CharacterFrame D ρ I) (g : G)
    (h : ∀ v ∈ D.idealCoordinates I, (ρ g).l.mulVec v = v) : A.τ g = 1 := by
  rw [A.atLoop, ComplexEmbedding.l_apply]
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [←mulVec_mulVec, ←mulVec_mulVec, h _ (A.space.le (A.E.mem_space v)), A.E.leftInverse, one_mulVec]
theorem CharacterFrame.unipotent (A : CharacterFrame D ρ I) {g : G}
    (h : IsNilpotent ((ρ g).l - 1)) : IsNilpotent (A.τ g - 1) := by
  rw [A.atLoop]
  exact unipotent_block _ (A.preserves g) h
include he in
theorem CharacterFrame.le_of_trace (A : CharacterFrame D ρ I) (B : CharacterFrame D ρ J)
    (hi : IsAtom I) (hI : finrank ℂ (D.idealCoordinates I) = 3)
    (ht : ∀ g, (A.τ g).trace = (B.τ g).trace) : I ≤ J := by
  by_contra hne
  obtain ⟨g, hk, hn⟩ := pairing_nonconstant D (D.idealCoordinates I) (by rw [hI]; decide)
    (blockTrace A.E - blockTrace B.E) (by
      intro x hx y
      rw [LinearMap.sub_apply, block_pairing D A.space hx,
        block_pairing_disjoint D B.space (hi.not_le_iff_disjoint.mp hne) hx, sub_zero]) 0
  obtain ⟨x, rfl⟩ := he.symm ▸ hk
  apply hn
  change (A.E.l (ρ x).l).trace - (B.E.l (ρ x).l).trace = 0
  rw [sub_eq_zero, ←A.atLoop, ←B.atLoop, ht]
end
end ZilberPink.Fuchsian.FrickeIdeal
