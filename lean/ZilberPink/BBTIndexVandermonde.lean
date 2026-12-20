import ZilberPink.BBTIndexTrace
import ZilberPink.PlaneBundleFrame
import ZilberPink.ACXGauge
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Meromorphic interpolation at a possibly branched value
-/

namespace ZilberPink.RiemannCover.LineProjection
open PathCover Set Function Filter Matrix
open scoped Topology
noncomputable section

private theorem solve {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.det ≠ 0) (v : Fin n → ℂ) :
    T.mulVec ((Tᵀ*T)⁻¹.mulVec (Tᵀ.mulVec v)) = v := by
  have h := isUnit_iff_ne_zero.mpr hT
  have ht : IsUnit Tᵀ.det := T.det_transpose.symm ▸ h
  rw [Matrix.mul_inv_rev, mulVec_mulVec,mulVec_mulVec,← mul_assoc,mul_nonsing_inv _ h,one_mul,
    nonsing_inv_mul _ ht,one_mulVec]

variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {B : LineProjection Ω} {v f : Ω → ℂ} {c : ℂ}

theorem Controlled.separates_near (hf : B.Controlled f) {s : punctured B.P}
    (hi : Injective (f ∘ Subtype.val ∘ B.sheets.list s)) (c : ℂ) :
    ∀ᶠ t in 𝓝[≠] c, ∃ u : punctured B.P, u.val = t ∧ Injective (f ∘ Subtype.val ∘ B.sheets.list u) := by
  have hd := (B.sheets.bad_finite hf.restrict s hi).image Subtype.val
  filter_upwards [Fuchsian.eventually_off B.P c,Fuchsian.eventually_off hd.toFinset c] with t ht hn
  let u : punctured B.P := ⟨t,ht⟩
  exact ⟨u,rfl,by_contra fun he => hn (hd.mem_toFinset.mpr ⟨u,he,rfl⟩)⟩

theorem NearFiber.interpolate (h : B.NearFiber c v) (hf : B.Controlled f) {s : punctured B.P}
    (hi : Injective (f ∘ Subtype.val ∘ B.sheets.list s)) :
    ∃ a : B.sheets.I → ℂ → ℂ, (∀ i, MeromorphicAt (a i) c) ∧
      ∀ᶠ t in 𝓝[≠] c, ∀ x, B.j x = t → v x = ∑ i, f x ^ i.val * a i t := by
  let I := B.sheets.I
  choose m hm he using fun i j : I => ((hf.pow (i.val+j.val)).nearFiber c).trace
  choose b hb hg using fun i : I => (((hf.pow i.val).nearFiber c).mul h).trace
  let M : ℂ → Matrix I I ℂ := fun t i j => m i j t
  let V := fun t i => b i t
  let a := fun i t => (M t)⁻¹.mulVec (V t) i
  have ha (i : I) : MeromorphicAt (a i) c := by
    exact MeromorphicAt.fun_sum fun j _ =>
      (Coordinates.PlaneBundle.mero_inv (F := M) (fun u w => (hm u w).meromorphicAt) i j).mul (hb j).meromorphicAt
  refine ⟨a,ha,?_⟩
  filter_upwards [hf.separates_near hi c,
    nhdsWithin_le_nhds (eventually_all.mpr fun i => eventually_all.mpr (he i)),
    nhdsWithin_le_nhds (eventually_all.mpr hg)] with t ht he' hg' x hx
  obtain ⟨u,rfl,hu⟩ := ht
  let T := vandermonde (f ∘ Subtype.val ∘ B.sheets.list u)
  let W := v ∘ Subtype.val ∘ B.sheets.list u
  have hm' : M u.val = Tᵀ*T := by
    ext i j
    rw [show M u.val i j = B.trace _ _ from he' i j u.property,B.trace_apply,mul_apply]
    exact Finset.sum_congr rfl fun k _ => pow_add _ _ _
  have hb' : V u.val = Tᵀ.mulVec W := by
    funext i
    exact (hg' i u.property).trans (B.trace_apply _ u)
  have heq : T.mulVec (fun i => a i u.val) = W := by
    change T.mulVec ((M u.val)⁻¹.mulVec (V u.val)) = _
    rw [hm',hb']
    exact solve _ (det_vandermonde_ne_zero_iff.mpr hu) W
  let y : B.good := ⟨x,show B.j x ∉ B.P from hx.symm ▸ u.property⟩
  obtain ⟨i,hiy⟩ := B.sheets.list_surj (show B.π y = u from Subtype.ext hx)
  have hh : v (B.sheets.list u i).val = ∑ j, f (B.sheets.list u i).val ^ j.val * a j u.val :=
    (congrFun heq i).symm
  rwa [hiy] at hh

end
end ZilberPink.RiemannCover.LineProjection
