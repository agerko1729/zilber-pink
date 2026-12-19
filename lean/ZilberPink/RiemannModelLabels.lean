import ZilberPink.RiemannModelFinite

/-!
# Local motion of the full unordered fiber
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

def branch (t : punctured P) (i : S.I) : ℂ → Ω := (S.A.chart (S.list t i)).lift

theorem branch_center (t : punctured P) (i : S.I) : S.branch t i t.val = S.list t i := by
  have h := (S.A.chart (S.list t i)).recover (S.A.mem _)
  change S.branch t i (π (S.list t i)).val = _ at h
  rwa [S.list_proj] at h

theorem branch_projects (t : punctured P) (i : S.I) :
    ∀ᶠ z in 𝓝 t.val, (π (S.branch t i z)).val = z := by
  let L := S.A.chart (S.list t i)
  have h : (π (S.list t i)).val ∈ L.domain := L.project (S.A.mem _)
  rw [S.list_proj] at h
  exact (L.open_domain.eventually_mem h).mono L.proj

variable [T2Space Ω]

theorem branch_inj (t : punctured P) : ∀ᶠ z in 𝓝 t.val, Injective (fun i => S.branch t i z) := by
  have h (i : S.I) : Continuous (S.branch t i) := (S.A.chart _).cont
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact .of_forall fun _ _ => he
  have hh : S.branch t i t.val ≠ S.branch t j t.val := by
    rw [S.branch_center,S.branch_center]
    exact (S.list_inj t).ne he
  exact ((isOpen_ne_fun (h i) (h j)).eventually_mem hh).mono fun _ hy he => (hy he).elim

theorem branch_eq_list (t : punctured P) :
    ∀ᶠ z in 𝓝 t.val, ∀ s : punctured P, s.val = z →
      ∃ e : Equiv.Perm S.I, ∀ i, S.branch t i z = S.list s (e i) := by
  filter_upwards [S.branch_inj t,eventually_all.mpr (S.branch_projects t)] with z hi h s hs
  have hh (i) : ∃ j, S.list s j = S.branch t i z :=
    S.list_surj (Subtype.ext ((h i).trans hs.symm))
  choose v hv using hh
  have hin : Injective v := fun i j he => hi ((hv i).symm.trans ((congrArg (S.list s) he).trans (hv j)))
  exact ⟨Equiv.ofBijective v ⟨hin,Finite.surjective_of_injective hin⟩,fun i => (hv i).symm⟩

end Sheets

end
end ZilberPink.RiemannCover
