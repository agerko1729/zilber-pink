import ZilberPink.RiemannMomentExistence

/-!
# Conjugating a coordinate model with pointwise separating entries
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Moments

variable {P Q : Finset ℂ} {n m : ℕ} (M : Model P n)

theorem Model.conjugate_of_distinct (σ : ℂ ≃+* ℂ) (hσ : ∀ z, z ∈ P ↔ σ z ∈ Q)
    (h : ∀ t, ∃ k, Injective (fun i => M.F.v (M.S.list t i) k)) :
    ∃ N : Model Q n, M.Conjugate σ N := by
  obtain ⟨b,a,ha⟩ := presents_cover M.S M.F h
  have hr : range M.F.pos = Moments.locus a := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,hi⟩ := M.S.list_surj (rfl : M.π x = M.π x)
      exact ⟨(M.π x).property,((ha _).satisfies_iff _).mpr ⟨i,congrArg M.F.v hi⟩⟩
    rintro ⟨hz,hv⟩
    let t : punctured P := ⟨v 0,hz⟩
    obtain ⟨i,hi⟩ := ((ha t).satisfies_iff _).mp hv
    refine ⟨M.S.list t i,funext fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact congrArg Subtype.val (M.S.list_proj t i)
    | succ j => exact congrFun hi j
  obtain ⟨e,he⟩ := homeomorph_of_presents M.S M.F a ha
  obtain ⟨N,hN⟩ := Moments.conjugate a M.S e he σ hσ
  refine ⟨N,?_⟩
  unfold Model.Conjugate
  rw [hr,← range_pos a M.S e he]
  exact hN

def Model.enlarge (F : M.S.CoordinatesOn m) : M.S.CoordinatesOn (n+m) where
  v x := Fin.append (M.F.v x) (F.v x)
  controlled i := by
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using M.F.controlled i
    | right i => simpa only [Fin.append_right] using F.controlled i
  separates x y he hv := M.F.separates x y he (funext fun i => by
    simpa only [Fin.append_left] using congrFun hv (Fin.castAdd m i))

end
end ZilberPink.RiemannCover
