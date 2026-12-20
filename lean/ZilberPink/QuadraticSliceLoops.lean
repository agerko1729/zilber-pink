import ZilberPink.QuadraticSlicePlane
import ZilberPink.RelativeLineLoops
import ZilberPink.FirstMonodromyGenerators

/-!
# Small quadratic perturbations of a line preserve loop surjectivity

Only the homotopies on finitely many compact loops need to stay in the open set.
-/

namespace ZilberPink.PathCover.QuadraticSlice

open Coordinates PolynomialOpen AffinePrincipal Set Function Filter unitInterval
open scoped Topology
noncomputable section

private theorem onto_of_generators {D : Set ℂ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(D,Y)) (g : C(X,Y)) (w : D) (x : X) (e : g x = f w)
    (hf : Surjective (FundamentalGroup.map f w)) {S : Set (Path w w)}
    (hS : Fuchsian.Infinitesimal.Generates S)
    (hl : ∀ γ ∈ S, ∃ δ : Path x x, (γ.map f.continuous).Homotopic ((δ.map g.continuous).cast e.symm e.symm)) :
    Surjective (FundamentalGroup.map g x) := by
  have hg : Surjective (FundamentalGroup.mapOfEq g e) := by
    intro y
    obtain ⟨a,rfl⟩ := hf y
    let T := (FundamentalGroup.mapOfEq g e).range.toSubmonoid.comap (FundamentalGroup.map f w)
    have hb : Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) ≤ T := by
      apply Submonoid.closure_le.mpr
      rintro _ ⟨γ,hγ,rfl⟩
      obtain ⟨δ,hd⟩ := hl γ hγ
      refine ⟨FundamentalGroup.fromPath (.mk δ),?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      exact Quotient.sound hd.symm
    rw [show Submonoid.closure _ = ⊤ from hS] at hb
    exact hb (show a ∈ (⊤ : Submonoid _) from mem_univ _)
  have hh (y : Y) (he : g x = y) : Surjective (FundamentalGroup.mapOfEq g he) →
      Surjective (FundamentalGroup.map g x) := by
    subst y
    rw [show FundamentalGroup.mapOfEq g rfl = FundamentalGroup.map g x from MonoidHom.ext (based_map_eq g)]
    exact id
  exact hh _ e hg

variable {d : ℕ} {p : Poly d} (L : AffineSlice p) (w : punctured L.P)

private theorem base (t : punctured L.P) :
    (L.inc w).val + (t.val - w.val) • L.velocity = (L.inc t).val := by
  rw [L.formula,L.formula,add_assoc,← add_smul,add_sub_cancel]

private theorem loop_near (γ : Path w w) :
    ∀ᶠ b : Vec d in 𝓝 0, ∀ (c : ℂ) (_ : c ≠ 0),
      let q := L.inc w
      let a := c • L.velocity
      let v := c^2 • b
      ∃ δ : Path (center q a v) (center q a v), (γ.map L.inc.continuous).Homotopic
        ((δ.map (inc q a v).continuous).cast (inc_center q a v).symm (inc_center q a v).symm) := by
  let q := L.inc w
  let z : I → ℂ := fun t => (γ t).val - w.val
  have hc : Continuous z := by unfold z; fun_prop
  let H := fun u : Vec d × (I × I) => (L.inc (γ u.2.2)).val + (u.2.1 : ℝ) • (z u.2.2 ^ 2 • u.1)
  have hH : Continuous H := by unfold H; fun_prop
  have he : ∀ᶠ b in 𝓝 0, ∀ u ∈ (univ : Set (I × I)), H (b,u) ∈ AffinePrincipal.region p := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have ho : IsOpen (AffinePrincipal.region p) := isOpen_ne_fun p.continuous_eval continuous_const
    apply (ho.preimage hH).mem_nhds
    change H (0,t) ∈ AffinePrincipal.region p
    simp [H]
  filter_upwards [he] with b hb c hn
  let a := c • L.velocity
  let v := c^2 • b
  have hv (t : I) : vector q a v (z t / c) = H (b,1,t) := by
    simp only [vector,a,v,smul_smul,div_mul_cancel₀ _ hn,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    change q.val + z t • L.velocity + z t ^ 2 • b = (L.inc (γ t)).val + (1 : ℝ) • (z t ^ 2 • b)
    rw [one_smul,show q.val + z t • L.velocity = _ from base L w (γ t)]
  have ht (t : I) : z t / c ∉ poles q a v := (valid _ _ _ _).mpr (by rw [hv]; exact hb _ (mem_univ _))
  let δ : Path (center q a v) (center q a v) := {
    toFun := fun t => ⟨z t / c,ht t⟩
    continuous_toFun := (hc.div_const _).subtype_mk _
    source' := Subtype.ext (by simp [z,center])
    target' := Subtype.ext (by simp [z,center]) }
  refine ⟨δ,⟨{
    toFun := fun t => ⟨H (b,t),hb _ (mem_univ _)⟩
    continuous_toFun := (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    map_zero_left := fun t => Subtype.ext (show H (b,0,t) = (L.inc (γ t)).val by simp [H])
    map_one_left := fun t => Subtype.ext (hv t).symm
    prop' := ?_ }⟩⟩
  intro s t ht
  apply Subtype.ext
  change H (b,s,t) = (L.inc (γ t)).val
  have hz : z t = 0 := by
    rcases ht with h|h
    · simp [z,h]
    simp [z,mem_singleton_iff.mp h]
  simp [H,hz]

theorem loops_near : ∀ᶠ b : Vec d in 𝓝 0, ∀ c : ℂ, c ≠ 0 →
    Surjective (FundamentalGroup.map (inc (L.inc w) (c • L.velocity) (c^2 • b))
      (center (L.inc w) (c • L.velocity) (c^2 • b))) := by
  obtain ⟨S,hS,hs⟩ := Fuchsian.Infinitesimal.exists_generating_loops L.P w
  letI := pathConnected_punctured L.P
  have hi := surjective_change_point L.inc (PathConnectedSpace.somePath L.w w) L.loops
  filter_upwards [hS.eventually_all.mpr (fun γ _ => loop_near L w γ)] with b hb c hc
  exact onto_of_generators L.inc _ w _ (inc_center _ _ _) hi hs fun γ hγ => hb γ hγ c hc

end
end ZilberPink.PathCover.QuadraticSlice
