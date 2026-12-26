import ZilberPink.ProjectivePaths
import ZilberPink.RiemannArithmeticModel
import ZilberPink.RiemannModelTopology
import ZilberPink.JointDominanceLoops

/-!
# Paths inside a locally closed set

A subset connected for the Zariski topology lies in one
classical path component of any locally closed set containing it.
In particular, one can find new paths after applying a field
automorphism. The image of a path need not be a classical path.
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Set
variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

theorem joined_of_preconnected {C D E : Set X} (hc : IsClosed C) (hd : IsClosed D)
    (he : IsPreconnected E) (hs : E ⊆ C \ D) {x y : X} (hx : x ∈ E) (hy : y ∈ E) :
    JoinedIn (M.value ⁻¹' (C \ D)) (M.point x) (M.point y) := by
  classical
  letI := M.noetherian
  obtain ⟨I,hI,hcl,hir,hi⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let J (u : X) := JoinedIn (M.value ⁻¹' (C \ D)) (M.point x) (M.point u)
  have hj : ∀ U ∈ I, ∀ u ∈ U ∩ E, ∀ v ∈ U ∩ E, J u → J v := by
    intro U hU u hu v hv h
    let Y : Subvariety X := ⟨U,hir U hU,hcl U hU⟩
    have p := M.isPathConnected_diff (Y:=Y) hd (fun a => (hs hu.2).2 (a hu.1))
    have hUC : U ⊆ C := hi.symm ▸ subset_sUnion_of_mem hU
    exact h.trans ((p.joinedIn (M.point u) ⟨hu.1,(hs hu.2).2⟩ (M.point v)
      ⟨hv.1,(hs hv.2).2⟩).mono (fun _ a => ⟨hUC a.1,a.2⟩))
  let F := {U ∈ I | ∃ u ∈ U ∩ E, J u}
  have closed (A : Set (Set X)) (ha : A ⊆ I) : IsClosed (⋃₀ A) := by
    rw [sUnion_eq_biUnion]
    exact (hI.subset ha).isClosed_biUnion fun u hu => hcl u (ha hu)
  have good {u} (hu : u ∈ E) (h : u ∈ ⋃₀ F) : J u := by
    obtain ⟨U,⟨hU,v,hv,hjv⟩,hu'⟩ := h
    exact hj U hU v hv u ⟨hu',hu⟩ hjv
  have bad {u} (hu : u ∈ E) (h : u ∈ ⋃₀ (I \ F)) : ¬ J u := by
    obtain ⟨U,hU,hu'⟩ := h
    exact fun h => hU.2 ⟨hU.1,u,⟨hu',hu⟩,h⟩
  have cover : E ⊆ ⋃₀ F ∪ ⋃₀ (I \ F) := by
    intro u hu
    obtain ⟨U,hU,hu'⟩ := hi.subset (hs hu).1
    by_cases h : U ∈ F
    · exact Or.inl ⟨U,h,hu'⟩
    exact Or.inr ⟨U,⟨hU,h⟩,hu'⟩
  have ha := (cover hx).resolve_right (fun h => bad hx h (JoinedIn.refl (hs hx)))
  rcases cover hy with hb | hb
  · exact good hy hb
  obtain ⟨z,hz,h₁,h₂⟩ := isPreconnected_closed_iff.mp he _ _ (closed F (fun _ h => h.1))
    (closed _ diff_subset) cover ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
  exact (bad hz h₂ (good hz h₁)).elim


/-- A conjugated chart is continuous with values in the Zariski topology. -/
theorem continuous_conjugate_chart {Y : Type} [TopologicalSpace Y]
    (u : Y → X) (v : Y → Vec n) (hv : Continuous v) (σ : ℂ ≃+* ℂ) (j : Fin n)
    (hn : ∀ y, M.rep (u y) j ≠ 0) (ht : ∀ y, M.chart j (u y) = σ ∘ v y) :
    Continuous u := by
  apply continuous_iff_isClosed.mpr
  intro C hc
  obtain ⟨D,hD,he⟩ := (M.closed_iff C).mp hc
  obtain ⟨F,hF⟩ := hD.1
  have eqn : u ⁻¹' C = ⋂ p ∈ F, {y | MvPolynomial.eval (v y) (p.map σ.symm.toRingHom) = 0} := by
    ext y
    rw [he,mem_preimage,mem_preimage]
    have hs : M.chart j (u y) = (M.rep (u y) j)⁻¹ • M.rep (u y) :=
      funext fun i => div_eq_inv_mul _ _
    rw [← AlgebraicCone.nonzero_smul_iff hD _ (inv_ne_zero (hn y)),← hs,ht,hF]
    simp only [mem_iInter,mem_setOf_eq]
    refine forall₂_congr fun p _ => ?_
    have h := MvPolynomial.map_eval σ.symm.toRingHom (σ ∘ v y) p
    rw [show σ.symm.toRingHom ∘ (σ ∘ v y) = v y from funext fun i => σ.symm_apply_apply _] at h
    rw [← h,map_eq_zero σ.symm.toRingHom]
  rw [eqn]
  exact isClosed_biInter fun p _ => isClosed_eq ((p.map σ.symm.toRingHom).continuous_eval.comp hv) continuous_const

end ZilberPink.Coordinates.ProjectiveModel

/-!
## Paths on finite covers of a plane correspondence

The equation and the nonvanishing condition on its derivative
define a locally closed set in a Segre product.
-/

namespace ZilberPink.RiemannCover.Model
open Energy Characters.Equation PathCover Coordinates MvPolynomial Set Function
noncomputable section
variable {P Q : Finset ℂ} {n m : ℕ} (M : Model P n) (N : Model Q m)

def pairLocus (p : MvPolynomial (Fin 2) ℂ) : Set (M.Ω × N.Ω) :=
  {t | eval ![(M.π t.1).val,(N.π t.2).val] p = 0}

variable [ConnectedSpace M.Ω] [ConnectedSpace N.Ω]
local notation "A" => M.F.model
local notation "B" => N.F.model
local notation "K" => ProjectiveModel.segre A B
local notation "j" => Segre.index (0:Fin (n+2)) (0:Fin (m+2))

private def imagePoint (t : M.Ω × N.Ω) : ProjectiveModel.Product A B :=
  ⟨(A).value (M.F.points t.1), (B).value (N.F.points t.2)⟩

private def liftPair : C((K).Points,M.Ω × N.Ω) :=
  ⟨fun u => (M.F.points.symm (((A).regular_fst B).onPoints u),
              N.F.points.symm (((A).regular_snd B).onPoints u)),
    (M.F.points.symm.continuous.comp ((A).regular_fst B).onPoints.continuous).prodMk
      (N.F.points.symm.continuous.comp ((A).regular_snd B).onPoints.continuous)⟩

private theorem lift_image (t : M.Ω × N.Ω) :
    liftPair M N ((K).point (imagePoint M N t)) = t :=
  Prod.ext (M.F.points.symm_apply_apply _) (N.F.points.symm_apply_apply _)

private theorem image_lift (u : (K).Points) : imagePoint M N (liftPair M N u) = (K).value u := by
  unfold imagePoint liftPair
  dsimp only [ContinuousMap.coe_mk,Prod.fst,Prod.snd]
  rw [M.F.points.apply_symm_apply,N.F.points.apply_symm_apply]
  rfl

private theorem joint_ne (u : ProjectiveModel.Product A B) : (K).rep u j ≠ 0 :=
  ((A).segre_nonzero_iff B).mpr ⟨Principal.nonzero _ _ _,Principal.nonzero _ _ _⟩

private theorem joint_chart (t : M.Ω × N.Ω) :
    (K).chart j (imagePoint M N t) = Segre.tensor (Fin.cons 1 (M.F.pos t.1)) (Fin.cons 1 (N.F.pos t.2)) := by
  rw [ProjectiveModel.segre_chart,imagePoint,M.F.chart_points,N.F.chart_points]

private def atPair : Fin 2 → Fin ((n+2)*(m+2)) := ![Segre.index 1 0,Segre.index 0 1]

private def zeroSet (p : MvPolynomial (Fin 2) ℂ) : Set (ProjectiveModel.Product A B) :=
  {u | eval ((K).chart j u) (rename (atPair (n:=n) (m:=m)) p) = 0}

private theorem closed_zero (p : MvPolynomial (Fin 2) ℂ) : IsClosed (zeroSet M N p) := by
  simpa only [joint_ne,ne_eq,not_false_eq_true,true_implies,zeroSet] using
    (K).isClosed_chart_equation j (rename (atPair (n:=n) (m:=m)) p)

private theorem mem_zero (p : MvPolynomial (Fin 2) ℂ) (t : M.Ω × N.Ω) :
    imagePoint M N t ∈ zeroSet M N p ↔ t ∈ M.pairLocus N p := by
  have h : (K).chart j (imagePoint M N t) ∘ atPair = ![(M.π t.1).val,(N.π t.2).val] := by
    rw [joint_chart]
    funext i
    fin_cases i <;> simp [atPair,Segre.tensor_index,Sheets.CoordinatesOn.pos]
  simp only [zeroSet,pairLocus,mem_setOf_eq,eval_rename,h]

variable {M N} {S : Model P n} {T : Model Q m} {σ : ℂ ≃+* ℂ}
    (s : S.Conjugate σ M) (t : T.Conjugate σ N)

omit [ConnectedSpace M.Ω] [ConnectedSpace N.Ω] in
private theorem pair_conjugate {p : MvPolynomial (Fin 2) ℂ} (hp : p.map σ.toRingHom = p) (z : S.Ω × T.Ω) :
    Prod.map s.map t.map z ∈ M.pairLocus N p ↔ z ∈ S.pairLocus T p := by
  have hh := MvPolynomial.map_eval σ.toRingHom ![(S.π z.1).val,(T.π z.2).val] p
  have he : σ.toRingHom ∘ ![(S.π z.1).val,(T.π z.2).val] =
      ![(M.π (s.map z.1)).val,(N.π (t.map z.2)).val] := by
    rw [s.proj,t.proj]
    funext i
    fin_cases i <;> rfl
  rw [he,hp] at hh
  change eval ![(M.π (s.map z.1)).val,(N.π (t.map z.2)).val] p = 0 ↔ _
  rw [← hh,map_eq_zero]
  rfl

private theorem joint_continuous : Continuous (imagePoint M N ∘ Prod.map s.map t.map) := by
  let f (z : S.Ω × T.Ω) := Segre.tensor (Fin.cons 1 (S.F.pos z.1)) (Fin.cons 1 (T.F.pos z.2))
  have ha (i : Fin (n+2)) : Continuous (fun z : S.Ω × T.Ω => (Fin.cons 1 (S.F.pos z.1) : Vec (n+2)) i) := by
    refine Fin.cases continuous_const (fun i => (continuous_apply i).comp (S.F.cont.comp continuous_fst)) i
  have hb (i : Fin (m+2)) : Continuous (fun z : S.Ω × T.Ω => (Fin.cons 1 (T.F.pos z.2) : Vec (m+2)) i) := by
    refine Fin.cases continuous_const (fun i => (continuous_apply i).comp (T.F.cont.comp continuous_snd)) i
  have hc : Continuous f := continuous_pi fun i =>
    (ha (finProdFinEquiv.symm i).1).mul (hb (finProdFinEquiv.symm i).2)
  apply (K).continuous_conjugate_chart _ f hc σ j (fun _ => joint_ne M N _)
  intro z
  rw [comp_apply,joint_chart]
  change Segre.tensor (Fin.cons 1 (M.F.pos (s.map z.1))) (Fin.cons 1 (N.F.pos (t.map z.2))) = σ ∘ f z
  rw [s.pos,t.pos]
  have h {d : ℕ} (x : Vec d) : Fin.cons 1 (σ ∘ x) = σ ∘ (Fin.cons 1 x : Vec (d+1)) :=
    funext fun i => Fin.cases (map_one σ).symm (fun _ => rfl) i
  rw [h,h]
  exact funext fun i => (map_mul σ _ _).symm

theorem joined_pair {p d : MvPolynomial (Fin 2) ℂ} (hp : p.map σ.toRingHom = p) (hd : d.map σ.toRingHom = d)
    {u v : S.Ω × T.Ω} (huv : JoinedIn (S.pairLocus T p \ S.pairLocus T d) u v) :
    JoinedIn (M.pairLocus N p \ M.pairLocus N d) (Prod.map s.map t.map u) (Prod.map s.map t.map v) := by
  let f := imagePoint M N ∘ Prod.map s.map t.map
  obtain ⟨γ,hγ⟩ := huv
  let E := range (f ∘ γ)
  have hz : IsPreconnected E := isPreconnected_range ((joint_continuous s t).comp γ.continuous)
  have hs : E ⊆ zeroSet M N p \ zeroSet M N d := by
    rintro _ ⟨i,rfl⟩
    simpa only [f,comp_apply,mem_diff,mem_zero,pair_conjugate s t hp,pair_conjugate s t hd] using hγ i
  have a : f u ∈ E := ⟨0,congrArg f γ.source⟩
  have b : f v ∈ E := ⟨1,congrArg f γ.target⟩
  have h := (K).joined_of_preconnected (closed_zero M N p) (closed_zero M N d) hz hs a b
  have hh := h.map_continuousOn (liftPair M N).continuous.continuousOn
  simp only [f,comp_apply,lift_image] at hh
  refine hh.mono ?_
  rintro _ ⟨z,hz',rfl⟩
  simpa only [mem_preimage,mem_diff,← mem_zero,image_lift] using hz'

end
end ZilberPink.RiemannCover.Model
