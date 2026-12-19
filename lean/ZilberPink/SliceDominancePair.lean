import ZilberPink.AffineLine
import ZilberPink.SPDimension
import ZilberPink.UFImageDimension

/-!
# A fiber product over the affine line as a single fiber
-/

namespace ZilberPink.Coordinates.SliceDominance

open ProjectiveModel Function Set
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {f : X → AffineLine.Space ∅} {g : T → AffineLine.Space ∅}

open AffineLine
local notation "L" => model ∅

def difference (u : (L).Product (L)) : Space ∅ := of (coord u.fst - coord u.snd) (by simp)

theorem regular_difference : ((L).segre (L)).RegularInCharts (L) difference := by
  let e := Segre.index (n := 2) (m := 2)
  intro u
  refine ⟨univ,e 0 0,0,![1,MvPolynomial.X (e 1 0) - MvPolynomial.X (e 0 1)],fun _ => 1,
    isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨?_,one_ne_zero,fun j => ?_⟩
  · simp [e,segre_rep_index]
  fin_cases j <;> simp [e,segre_chart,Segre.tensor_index,difference]

def pairs (M : ProjectiveModel X n) (N : ProjectiveModel T m)
    (f : X → Space ∅) (g : T → Space ∅) (Y : Subvariety X) (Z : Subvariety T) : Set (M.Product N) :=
  {u | u.fst ∈ (Y : Set X) ∧ u.snd ∈ (Z : Set T) ∧ f u.fst = g u.snd}

variable (hf : M.RegularInCharts (L) f) (hg : N.RegularInCharts (L) g)
    (Y : Subvariety X) (Z : Subvariety T)
include hf hg

theorem exists_fiber : ∃ k : M.Product N → Space ∅, (M.segre N).RegularInCharts (L) k ∧
    pairs M N f g Y Z = fiberIn k (M.productVariety N Y Z) (of 0 (by simp)) := by
  let h := regular_difference.comp ((hf.comp (M.regular_fst N)).segreMk (hg.comp (M.regular_snd N)))
  refine ⟨_,h,Set.ext fun u => ?_⟩
  change (_ ∧ _ ∧ f u.fst = g u.snd) ↔
    (_ ∧ _) ∧ difference ⟨f u.fst,g u.snd⟩ = of 0 _
  simp only [← coord_injective.eq_iff,difference,coord_of,sub_eq_zero,and_assoc]

theorem closed : IsClosed (pairs M N f g Y Z) := by
  obtain ⟨k,h,he⟩ := exists_fiber hf hg Y Z
  rw [he]
  exact h.closed_fiberIn _ _

theorem dimension [IrreducibleSpace X] [IrreducibleSpace T] {W : Subvariety (M.Product N)}
    (hW : W ∈ maximalMembers (inside (pairs M N f g Y Z))) :
    sdim Y + sdim Z - 1 ≤ sdim W := by
  obtain ⟨k,h,he⟩ := exists_fiber hf hg Y Z
  rw [he] at hW
  have hr := h.fiber_dim hW
  have hs := (sdim_strictMono ((L).height_lt_top (whole _))).monotone
    (le_whole (h.imageClosure (M.productVariety N Y Z)))
  rw [sdim_whole] at hs
  rw [M.sdim_productVariety] at hr
  omega

end
end ZilberPink.Coordinates.SliceDominance
