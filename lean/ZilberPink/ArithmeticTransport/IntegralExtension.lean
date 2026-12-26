import ZilberPink.AAIDyadic
import ZilberPink.ArithmeticCurveAdjoint
import ZilberPink.CurveSemidirectOrbit

/-!
# Arithmetic extensions on the given integral lattice

After an open restriction of the arithmetic factor, the moving
adjoint acts on the original dyadic lattice. The geometric factor
remains intact. This is the lattice step of §4 of the manuscript.
-/

/-!
## Preserving the given dyadic lattice

The integral-entry condition alone gives a submonoid. Imposing it also
on the inverse gives an open subgroup and keeps the original basis
-/

namespace ZilberPink.Trace

open Set
noncomputable section

variable {G : Type} [Group G] {r : ℕ}
local notation "J" => (algebraMap ℤ_[2] ℚ_[2])
local notation "Q" => Matrix (Fin r) (Fin r) ℚ_[2]
local notation "R" => Matrix (Fin r) (Fin r) ℤ_[2]

def IntegralEntries (M : Q) : Prop := ∀ i j, ‖M i j‖ ≤ 1

def IntegralEntries.lift {M : Q} (h : IntegralEntries M) : R := fun i j => ⟨M i j, h i j⟩

theorem integral_map (M : R) : IntegralEntries (M.map J) := fun i j => (M i j).property

theorem IntegralEntries.mul {M N : Q} (hm : IntegralEntries M) (hn : IntegralEntries N) :
    IntegralEntries (M * N) := by
  have h := integral_map (hm.lift * hn.lift)
  rw [Matrix.map_mul] at h
  exact h

theorem integral_dyadic (ρ : G →* Matrix (Fin r) (Fin r) ℤ) (g : Completion G) :
    IntegralEntries (dyadic ρ g) := integral_map (completedMatrices ρ g)

private theorem integral_open : IsOpen {M : Q | IntegralEntries M} := by
  have h : IsOpen {x : ℚ_[2] | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
      IsUltrametricDist.isOpen_closedBall (0 : ℚ_[2]) one_ne_zero
  simp only [IntegralEntries, setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    h.preimage (continuous_id.matrix_elem i j)

variable (A : G →* Matrix (Fin r) (Fin r) ℚ_[2])

def integralGroup : Subgroup G where
  carrier := {g | IntegralEntries (A g) ∧ IntegralEntries (A g⁻¹)}
  one_mem' := by
    have h := integral_map (1 : R)
    rw [Matrix.map_one J (map_zero J) (map_one J)] at h
    simpa using h
  inv_mem' h := ⟨h.2, by rw [inv_inv]; exact h.1⟩
  mul_mem' h k := by
    constructor
    · rw [map_mul]; exact h.1.mul k.1
    rw [mul_inv_rev, map_mul]; exact k.2.mul h.2

theorem integralGroup_open [TopologicalSpace G] [ContinuousInv G] (hc : Continuous A) :
    IsOpen (integralGroup A : Set G) :=
  (integral_open.preimage hc).inter (integral_open.preimage (hc.comp continuous_inv))

variable (h : ∀ g, IntegralEntries (A g))

private theorem cast_inj {M N : R} (h : M.map J = N.map J) : M = N := by
  ext i j
  exact Subtype.ext (congrArg (fun X : Q => X i j) h)

def integralAction : G →* R where
  toFun g := (h g).lift
  map_one' := by
    apply cast_inj
    rw [Matrix.map_one J (map_zero J) (map_one J)]
    exact map_one A
  map_mul' g k := by
    apply cast_inj
    rw [Matrix.map_mul]
    exact map_mul A g k

theorem integralAction_map (g : G) : (integralAction A h g).map J = A g := rfl

theorem integralAction_continuous [TopologicalSpace G] (hc : Continuous A) :
    Continuous (integralAction A h) :=
  continuous_matrix fun i j => (hc.matrix_elem i j).subtype_mk _

end
end ZilberPink.Trace

/-!
## Shrinking only the arithmetic factor

Integral geometric matrices remain available after restricting the
arithmetic subgroup. The representation uses the original marking
-/

namespace ZilberPink.Coordinates.CurveAction

open Arithmetic SemidirectProduct Set Trace
noncomputable section

variable {F G : Type} [Group F] [Group G] [TopologicalSpace F] [TopologicalSpace G]
    (α : G →* MulAut F) {r : ℕ} (ρ : F →* Square ℚ_[2] r)

abbrev above (K : Subgroup G) : Subgroup (Total α) := K.comap rightHom

def fibreIn (K : Subgroup G) : F →* above α K :=
  inl.codRestrict _ (fun _ => K.one_mem)

def anchorIn (K : Subgroup G) : K →* above α K :=
  (inr.comp K.subtype).codRestrict _ (fun g => g.property)

structure IntegralExtension where
  base : Subgroup G
  opened : IsOpen (base : Set G)
  τ : above α base →* Matrix (Fin r) (Fin r) ℤ_[2]
  continuous : Continuous τ
  restricts : ∀ u, (τ (fibreIn α base u)).map (algebraMap ℤ_[2] ℚ_[2]) = ρ u
  image : ∀ t, InClosure ℚ_[2] (range ρ) ((τ t).map (algebraMap ℤ_[2] ℚ_[2]))

namespace IntegralExtension

variable {α ρ} (S : IntegralExtension α ρ)

abbrev full := above α S.base

theorem full_open : IsOpen (S.full : Set (Total α)) :=
  S.opened.preimage (continuous_right α)

def restrict (K : Subgroup G) (h : K ≤ S.base) (ho : IsOpen (K : Set G)) : IntegralExtension α ρ := by
  let f := Subgroup.inclusion (show above α K ≤ S.full from fun _ hg => h hg)
  exact ⟨K, ho, S.τ.comp f, S.continuous.comp (continuous_subtype_val.subtype_mk _),
    S.restricts, fun t => S.image (f t)⟩

/-- A section above a smaller base generates with the geometric factor
precisely the preimage of that base. -/
theorem index_of_section {V : Type} [Group V] (ι : G →* V) (hi : Function.Injective ι)
    {H : Subgroup V} (f : H →* S.full) (hr : ∀ g, ι (f g).val.right = g.val) :
    ((fibreIn α S.base).range ⊔ f.range).index = H.relIndex (S.base.map ι) := by
  let π : S.full →* V := ι.comp (rightHom.comp S.full.subtype)
  have hπ : π.range = S.base.map ι := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩; exact ⟨g.val.right, g.property, rfl⟩
    rintro _ ⟨g, hg, rfl⟩; exact ⟨anchorIn α S.base ⟨g, hg⟩, rfl⟩
  have hk : (fibreIn α S.base).range = π.ker := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩; exact map_one ι
    intro t ht
    exact ⟨t.val.left, Subtype.ext (SemidirectProduct.ext rfl (hi ((map_one ι).trans ht.symm)))⟩
  have hm : f.range.map π = H := by
    rw [← MonoidHom.range_comp, show π.comp f = H.subtype from MonoidHom.ext hr, Subgroup.range_subtype]
  rw [hk, sup_comm,← Subgroup.comap_map_eq, hm, Subgroup.index_comap, hπ]

theorem intertwines {t : S.full} {u v : F}
    (h : t * fibreIn α S.base u * t⁻¹ = fibreIn α S.base v) :
    let A := (S.τ t).map (algebraMap ℤ_[2] ℚ_[2])
    A * ρ u = ρ v * A := by
  have he := congrArg (fun k => (S.τ k).map (algebraMap ℤ_[2] ℚ_[2])) (mul_inv_eq_iff_eq_mul.mp h)
  simpa only [map_mul, Matrix.map_mul, S.restricts] using he

end IntegralExtension

theorem exists_integral_extension [IsTopologicalGroup G] (H : Subgroup (Total α))
    (hf : kernel α ≤ H) (ho : IsOpen (H : Set (Total α)))
    (A : H →* Square ℚ_[2] r) (hc : Continuous A)
    (he : ∀ u, A ⟨inl u, hf rfl⟩ = ρ u)
    (hi : ∀ u, IntegralEntries (ρ u))
    (hz : ∀ t, InClosure ℚ_[2] (range ρ) (A t)) :
    ∃ (S : IntegralExtension α ρ) (hs : S.full ≤ H), ∀ t : S.full,
      (S.τ t).map (algebraMap ℤ_[2] ℚ_[2]) = A ⟨t.val, hs t.property⟩ := by
  let V := H.comap (inr : G →* Total α)
  let B : V →* H := (inr.comp V.subtype).codRestrict H (fun g => g.property)
  have hb : Continuous B := ((continuous_include α).comp continuous_subtype_val).subtype_mk _
  let U := integralGroup (A.comp B)
  let K := U.map V.subtype
  have hk : IsOpen (K : Set G) :=
    (ho.preimage (continuous_include α)).isOpenMap_subtype_val _ (integralGroup_open (A.comp B) (hc.comp hb))
  have hfull : above α K ≤ H := by
    rintro t ⟨g, _, hg⟩
    change g.val = t.right at hg
    rw [← inl_left_mul_inr_right t,← hg]
    exact H.mul_mem (hf rfl) g.property
  let C := A.comp (Subgroup.inclusion hfull)
  have ht (t : above α K) : IntegralEntries (C t) := by
    obtain ⟨g, hg, hr⟩ := t.property
    have eqn : (Subgroup.inclusion hfull) t = ⟨inl t.val.left, hf rfl⟩ * B g := by
      apply Subtype.ext
      change t.val = inl t.val.left * inr g.val
      rw [show g.val = t.val.right from hr, inl_left_mul_inr_right]
    change IntegralEntries (A ((Subgroup.inclusion hfull) t))
    rw [eqn, map_mul, he]
    exact (hi _).mul hg.1
  let S : IntegralExtension α ρ :=
    ⟨K, hk, integralAction C ht, integralAction_continuous C ht (hc.comp (continuous_subtype_val.subtype_mk _)),
      he, fun t => hz ((Subgroup.inclusion hfull) t)⟩
  exact ⟨S, hfull, fun _ => rfl⟩

end
end ZilberPink.Coordinates.CurveAction

/-!
## The original dyadic lattice for a moving adjoint with finite arithmetic trace orbit
-/

namespace ZilberPink.Coordinates

open ZilberPink.Arithmetic CurveAction SemidirectProduct Set
noncomputable section

section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {x : X} {V : Variation M r} {hs : M.Smooth} (D : V.MonodromySplit hs x)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (α : G →* MulAut (M.LoopCompletion x))

theorem Variation.MonodromySplit.integral_of_adjoint (H : Subgroup (Total α))
    (hf : kernel α ≤ H) (ho : IsOpen (H : Set (Total α)))
    (A : D.AdjointExtension (insideRep (geometricRep α (D.moving.variation.dyadicPi x)) H))
    (hc : ∀ v, Continuous (fun g => A.action g v))
    (hz : ∀ g, InClosure ℚ_[2] (range (geometricRep α (D.moving.variation.dyadicPi x))) (A.matrixAction g)) :
    ∃ (S : IntegralExtension α (D.moving.variation.dyadicPi x)) (h : S.full ≤ H),
      ∀ t : S.full, (S.τ t).map (algebraMap ℤ_[2] ℚ_[2]) = A.matrixAction ⟨t.val, h t.property⟩ := by
  apply exists_integral_extension α _ H hf ho A.matrixAction (A.continuous_matrixAction hc)
  · exact fun u => A.matrixAction_restricts ⟨⟨inl u, hf rfl⟩, rfl⟩
  · exact Trace.integral_dyadic _
  have he : range (geometricRep α (D.moving.variation.dyadicPi x)) = range (D.moving.variation.dyadicPi x) := by
    change range (D.moving.variation.dyadicPi x ∘ leftEquiv α) = _
    rw [range_comp,(leftEquiv α).surjective.range_eq, image_univ]
  rwa [he] at hz

variable {P : Finset ℂ} {F : M.CurveProjection P} (hF : F.Arithmetic) (hx : M.AlgebraicPoint x)

theorem ProjectiveModel.CurveProjection.Arithmetic.HasAdjoint.integral
    (h : hF.HasAdjoint hx D) : Nonempty (IntegralExtension (hF.galoisAction hx) (D.moving.variation.dyadicPi x)) := by
  obtain ⟨H, hf, _, ho, A, _, hc, hz, _⟩ := h
  obtain ⟨S, _⟩ := D.integral_of_adjoint _ H hf ho A hc hz
  exact ⟨S⟩

end

end
end ZilberPink.Coordinates
