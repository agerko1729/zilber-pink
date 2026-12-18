import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Set.Card

/-!
# Orbit transport and passage through a finite cover (§§6–7)

All actions are given. In particular these lemmas do not construct étale
fundamental groups, prove local triviality, find separated points, or
prove that a filtered connection has a model over the algebraic numbers.
-/

namespace ZilberPink.Energy

open MulAction

section FiniteIndex

variable {G X : Type*} [Group G] [MulAction G X]

/-- The index bound used on the open image of the approximating curve.
The index need only be finite separately for each curve. -/
theorem finite_orbit_of_finiteIndex (H : Subgroup G) (x : X)
    (hH : H.index ≠ 0) (hfin : (orbit H x).Finite) :
    (orbit G x).Finite ∧ (orbit G x).ncard ≤ H.index * (orbit H x).ncard := by
  let J := stabilizer G x
  have hj : J.subgroupOf H = stabilizer H x := by ext; rfl
  have hprod : (J ⊓ H).index = H.index * (orbit H x).ncard := by
    rw [← Subgroup.relIndex_mul_index (inf_le_right : J ⊓ H ≤ H),
      Subgroup.inf_relIndex_right, Subgroup.relIndex, hj, index_stabilizer, mul_comm]
  have hd : (orbit G x).ncard ∣ H.index * (orbit H x).ncard := by
    rw [← index_stabilizer, ← hprod]
    exact Subgroup.index_dvd_of_le (inf_le_left : J ⊓ H ≤ J)
  have hp : 0 < (orbit H x).ncard :=
    (Set.ncard_pos hfin).2 ⟨x, mem_orbit_self x⟩
  have hn := mul_pos (Nat.pos_of_ne_zero hH) hp
  exact ⟨Set.finite_of_ncard_ne_zero (ne_zero_of_dvd_ne_zero hn.ne' hd), Nat.le_of_dvd hn hd⟩

/-- A finite equivariant family of possible summands above each object in a
finite orbit gives a finite orbit of the chosen summand. The construction
and finiteness of the families are hypotheses. -/
theorem finite_orbit_of_summands {Y : Type*} [MulAction G Y]
    (summands : X → Set Y) (x : X) (y : Y) (hy : y ∈ summands x)
    (hact : ∀ (g : G) (v : Y), v ∈ summands x → g • v ∈ summands (g • x))
    (hs : ∀ z ∈ orbit G x, (summands z).Finite) (hx : (orbit G x).Finite) :
    (orbit G y).Finite := by
  refine (hx.biUnion hs).subset ?_
  rintro _ ⟨g, rfl⟩
  exact Set.mem_iUnion_of_mem (g • x) (Set.mem_iUnion_of_mem ⟨g, rfl⟩ (hact g y hy))

end FiniteIndex

/-- An action by precomposition with inverse transport. We wrap functions
to distinguish this action from a possible action on their values. -/
@[ext] structure TraceFunction (F R : Type*) where
  val : F → R

namespace TraceFunction

variable {B B' F F' R : Type*} [Group B] [Group B'] [MulAction B F] [MulAction B' F']

instance : MulAction B (TraceFunction F R) where
  smul b χ := ⟨fun z => χ.val (b⁻¹ • z)⟩
  one_smul χ := by
    ext z
    change χ.val ((1 : B)⁻¹ • z) = χ.val z
    simp
  mul_smul b c χ := by
    ext z
    change χ.val ((b * c)⁻¹ • z) = χ.val (c⁻¹ • (b⁻¹ • z))
    rw [mul_inv_rev, mul_smul]

/-- Restriction of a trace function to another fiber group. -/
def pull (q : F' → F) (χ : TraceFunction F R) : TraceFunction F' R :=
  ⟨χ.val ∘ q⟩

theorem pull_injective {q : F' → F} (hq : Function.Surjective q) :
    Function.Injective (pull (R := R) q) := by
  intro χ ψ h
  ext z
  obtain ⟨w, rfl⟩ := hq z
  exact congrArg (fun t => t.val w) h

/-- Equivariance only needs to hold after evaluation by the given
character. Thus commuting up to an inner automorphism suffices for
conjugation-invariant functions. -/
theorem pull_smul (q : F' → F) (a : B →* B') (χ : TraceFunction F R)
    (h : ∀ (b : B) (z : F'), χ.val (q (a b • z)) = χ.val (b • q z)) (b : B) :
    pull q (b • χ) = a b • pull q χ := by
  ext z
  change χ.val (b⁻¹ • q z) = χ.val (q ((a b)⁻¹ • z))
  rw [← map_inv, h]

/-- Surjectivity on the fiber lets us recover finite orbit upstairs from
finite orbit of the pullback. The acting groups may differ. -/
theorem finite_of_pull (q : F' → F) (a : B →* B') (χ : TraceFunction F R)
    (hq : Function.Surjective q)
    (h : ∀ (b : B) (z : F'), χ.val (q (a b • z)) = χ.val (b • q z))
    (hf : (orbit B' (pull q χ)).Finite) : (orbit B χ).Finite := by
  refine Set.Finite.of_injOn ?_ (pull_injective hq).injOn hf
  rintro _ ⟨b, rfl⟩
  exact ⟨a b, (pull_smul q a χ h b).symm⟩

/-- The arithmetic orbit at one parameter is bijective with the
arithmetic orbit at the other when transport identifies the two actions
on the whole base. -/
theorem orbit_transport (q : F' ≃ F) (a : B ≃* B') (χ : TraceFunction F R)
    (h : ∀ (b : B) (z : F'), q (a b • z) = b • q z) :
    Set.BijOn (pull q) (orbit B χ) (orbit B' (pull q χ)) := by
  have he (b : B) : pull q (b • χ) = a b • pull q χ :=
    pull_smul q a.toMonoidHom χ (fun c z => congrArg χ.val (h c z)) b
  refine ⟨?_, (pull_injective q.surjective).injOn, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨a b, (he b).symm⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨b, rfl⟩ := a.surjective c
    exact ⟨b • χ, ⟨b, rfl⟩, he b⟩

/-- Sections act by conjugation on embedded kernels. Commuting transport
squares for the sections and kernels imply equivariance of the fiber
identification and hence a bijection on trace-function orbits. -/
theorem orbit_transport_of_sections {A A' : Type*} [Group A] [Group A']
    (j : F → A) (j' : F' → A') (s : B →* A) (s' : B' →* A')
    (t : A ≃* A') (a : B ≃* B') (q : F' ≃ F) (χ : TraceFunction F R)
    (hj : Function.Injective j)
    (hk : ∀ z, t (j (q z)) = j' z) (hs : ∀ b, t (s b) = s' (a b))
    (hact : ∀ b z, j (b • z) = s b * j z * (s b)⁻¹)
    (hact' : ∀ b z, j' (b • z) = s' b * j' z * (s' b)⁻¹) :
    Set.BijOn (pull q) (orbit B χ) (orbit B' (pull q χ)) := by
  apply orbit_transport q a χ
  intro b z
  apply hj
  apply t.injective
  rw [hk, hact', hact, map_mul, map_mul, map_inv, hk, hs]

end TraceFunction

/-- A homomorphism from a finitely generated group into a fixed finite
set of possible images is determined by its values on the generators. -/
theorem finite_homs_with_values {F M : Type*} [Group F] [Monoid M]
    (S : Set F) (hs : S.Finite) (hgen : Subgroup.closure S = ⊤)
    (T : Set M) (ht : T.Finite) :
    Set.Finite {f : F →* M | ∀ z, f z ∈ T} := by
  letI := hs.to_subtype
  letI := ht.to_subtype
  let e : {f : F →* M // ∀ z, f z ∈ T} → (S → T) := fun f z => ⟨f.val z, f.property z⟩
  have he : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro z hz
    exact congrArg (fun u : S → T => (u ⟨z, hz⟩).val) h
  exact Set.finite_coe_iff.mp (Finite.of_injective e he)

/-- The finite-image case in §7.1. The map `tr` can be any matrix trace;
only finite generation and the finite image of the representation are used. -/
theorem finite_orbit_of_finite_image {B F M R : Type*} [Group B] [Group F] [Monoid M]
    [MulDistribMulAction B F] (S : Set F) (hs : S.Finite) (hgen : Subgroup.closure S = ⊤)
    (ρ : F →* M) (hfin : (Set.range ρ).Finite) (tr : M → R) :
    (orbit B (TraceFunction.mk (tr ∘ ρ))).Finite := by
  let v := fun f : F →* M => TraceFunction.mk (tr ∘ f)
  have hf := finite_homs_with_values S hs hgen (Set.range ρ) hfin
  refine (hf.image v).subset ?_
  rintro _ ⟨b, rfl⟩
  let f : F →* M :=
    { toFun := fun z => ρ (b⁻¹ • z)
      map_one' := by simp
      map_mul' := by intro x y; rw [smul_mul', map_mul] }
  exact ⟨f, fun z => ⟨b⁻¹ • z, rfl⟩, rfl⟩

end ZilberPink.Energy
