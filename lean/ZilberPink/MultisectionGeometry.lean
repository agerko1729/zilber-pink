import ZilberPink.MultisectionInduction
import ZilberPink.MultisectionProjection
import ZilberPink.MultisectionExtension
import ZilberPink.SpreadRange

/-!
# A multisection over a Zariski open

The multisection need not be embedded, and the open set
need not be defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates

open Set Function
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

def cutMap {C : ModelObj} {g : C.X → A.X} {U : Set B.X} (h : ∀ x, f (g x) ∈ U) (x : C.X) : U :=
  ⟨f (g x),h x⟩

include hf in
theorem ProjectiveModel.RegularInCharts.cutMap {C : ModelObj} {g : C.X → A.X}
    (hg : C.M.RegularInCharts A.M g) {U : Set B.X} (ho : IsOpen U) (h : ∀ x, f (g x) ∈ U) :
    C.M.RegularInCharts (B.M.restrictOpen ho) (Coordinates.cutMap h) :=
  (B.M.sameCoordinates_restrictOpen ho).regular_of_comp (hf.comp hg)

structure Multisection where
  C : ModelObj
  g : C.X → A.X
  regular : C.M.RegularInCharts A.M g
  U : Set B.X
  isOpen : IsOpen U
  image : ∀ x, f (g x) ∈ U
  cover : IsCoveringMap (hf.cutMap regular isOpen image).onPoints
  y : C.X
  finite : (cutMap image ⁻¹' {cutMap image y}).Finite

namespace Multisection

variable {hf} (R : Multisection hf)

instance : IrreducibleSpace R.U := B.irreducible_openPart R.isOpen ⟨_,R.image R.y⟩

abbrev O := B.openPart R.isOpen
abbrev z := R.g R.y
abbrev w := cutMap R.image R.y
abbrev map := hf.cutMap R.regular R.isOpen R.image
abbrev incl := (B.M.sameCoordinates_restrictOpen R.isOpen).regular

theorem loops (t : R.C.M.Loops R.y) :
    hf.loops R.z (R.regular.loops R.y t) = R.incl.loops R.w (R.map.loops R.y t) := by
  have h := PathCover.loops_comp hf.onPoints R.regular.onPoints (R.C.M.point R.y)
  have h' := PathCover.loops_comp R.incl.onPoints R.map.onPoints (R.C.M.point R.y)
  exact (DFunLike.congr_fun h t).symm.trans (DFunLike.congr_fun h' t)

theorem exists_powerProjection {r : ℕ} (V : Variation A.M r)
    (h : ∀ g, hf.loops R.z g = 1 → V.piMatrices (A.M.point R.z) g = 1) :
    ∃ (s : ℕ) (W : Variation R.O.M s),
      Nonempty (PowerProjection (hf.loops R.z) (R.incl.loops R.w)
        (V.piMatrices (A.M.point R.z)) (W.piMatrices (R.O.M.point R.w))) := by
  let i := hf.loops R.z
  let j := R.incl.loops R.w
  let σ := V.piMatrices (A.M.point R.z)
  have he (a b : A.M.Loops R.z) (he : i a = i b) : σ a = σ b := by
    have hh : i (a*b⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
    calc
      σ a = σ (a*b⁻¹*b) := by rw [inv_mul_cancel_right]
      _ = σ b := by rw [map_mul,show σ (a*b⁻¹) = 1 from h _ hh,one_mul]
  obtain ⟨F,ρ,W,_,hρ,hW⟩ := Variation.exists_induced_cover (B := R.O) R.map R.cover R.y (V.pullback R.regular) R.finite
  refine ⟨_,W,?_⟩
  change Nonempty (PowerProjection i j σ (W.piMatrices (R.O.M.point (cutMap R.image R.y))))
  rw [hW]
  refine F.exists_powerProjection i j σ ρ ?_ ?_
  · intro l
    obtain ⟨t,rfl⟩ := (R.map.loops R.y).rangeRestrict_surjective l
    exact ⟨_,R.loops t⟩
  intro l a ha
  obtain ⟨t,rfl⟩ := (R.map.loops R.y).rangeRestrict_surjective l
  rw [hρ,V.piMatrices_pullback]
  exact he _ a ((R.loops t).trans ha.symm)

end Multisection
end
end ZilberPink.Coordinates
