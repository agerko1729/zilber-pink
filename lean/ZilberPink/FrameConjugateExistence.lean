import ZilberPink.FrameConjugateGood
import ZilberPink.RiemannMomentExistence

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover MvPolynomial
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}

theorem controlled (c : M.Conjugate σ N) {f : M.Ω → ℂ} (hf : M.S.Controlled f) :
    N.S.Controlled (scalar c f) := by
  refine ⟨fun y => ?_,grows c hf⟩
  let L := N.S.A.chart y
  obtain ⟨p,q,hq,he⟩ := M.S.ratio M.F.pos_inj M.F.controlled_pos (X 0)
    (by simp [Sheets.CoordinatesOn.pos]) hf (c.symm.map y)
  let u := fun (p : PrimeChart.Pol (n+1)) z => eval (N.F.pos z) (p.map σ.toRingHom)
  have hu (p) (z : N.Ω) : u p z = σ (eval (M.F.pos (c.symm.map z)) p) := by
    have hv := (MvPolynomial.map_eval σ.toRingHom (M.F.pos (c.symm.map z)) p).symm
    change MvPolynomial.eval (σ ∘ M.F.pos (c.symm.map z)) _ = _ at hv
    rwa [← c.pos,c.map_symm] at hv
  have ha (p) : AnalyticAt ℂ (u p ∘ L.lift) (N.π y).val :=
    (Sheets.Controlled.polynomial N.F.controlled_pos (p.map σ.toRingHom)).analytic y
  have hb : (u q ∘ L.lift) (N.π y).val ≠ 0 := by
    rw [comp_apply,show L.lift (N.π y).val = y from L.recover (N.S.A.mem y),hu]
    exact (map_ne_zero σ).mpr hq
  refine ((ha p).div (ha q) hb).congr ?_
  filter_upwards [(ha q).continuousAt.eventually_ne hb] with t ht
  apply (div_eq_iff ht).mpr
  change u p (L.lift t) = _ * u q (L.lift t)
  rw [hu,hu,he,map_mul]
  rfl

/-- Every chosen coordinate presentation has conjugates. The deleted
parameters may move, and no algebraicity is required for this assertion. -/
theorem exists_model (M : Model P n) (σ : ℂ ≃+* ℂ) (hσ : ∀ z, z ∈ P ↔ σ z ∈ Q) :
    ∃ N : Model Q n, M.Conjugate σ N := by
  obtain ⟨k,m,a,e,he⟩ := Moments.exists_presentation M.S
  let W := Model.of (Moments.coordinates a M.S e he)
  obtain ⟨B,hB⟩ := Moments.conjugate a M.S e he σ hσ
  change W.Conjugate σ B at hB
  let v (y : B.Ω) : Fin n → ℂ := σ ∘ M.F.v (hB.symm.map y)
  let F : B.S.CoordinatesOn n := {
    v := v
    controlled := fun i => controlled hB (M.F.controlled i)
    separates := fun x y hp hv => by
      apply hB.symm.equiv.injective
      change hB.symm.map x = hB.symm.map y
      apply M.F.separates
      · apply Subtype.ext
        change (W.π _).val = (W.π _).val
        rw [hB.symm.proj,hB.symm.proj,hp]
      exact funext fun i => σ.injective (congrFun hv i) }
  refine ⟨Model.of F,?_⟩
  have hv (x : W.Ω) : F.pos (hB.map x) = σ ∘ M.F.pos x := by
    funext i
    cases i using Fin.cases with
    | zero => exact hB.proj x
    | succ j =>
      change σ (M.F.v (hB.symm.map (hB.map x)) j) = _
      rw [hB.symm_map]
      rfl
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨hB.map x,hv x⟩
  rintro _ ⟨y,rfl⟩
  exact ⟨_,mem_range_self (hB.symm.map y),(hv _).symm.trans (congrArg F.pos (hB.map_symm y))⟩

theorem hasConjugates (M : Model P n) : M.HasConjugates := fun σ hσ => exists_model M σ hσ

end
end ZilberPink.FrameConjugate
