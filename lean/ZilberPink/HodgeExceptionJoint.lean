import ZilberPink.HodgeExceptionCount

/-!
# Countable observations and locally constant level images
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

theorem ArithmeticLeaves.rank_zero_near (H : ArithmeticLeaves C M)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f t i)) (h₀ : projectedRank M f = 0) :
    ∀ᶠ t in 𝓝 0, ∀ᶠ y in 𝓝 t, M y = M t → f y = f t := by
  obtain ⟨j,s,A,_,h⟩ := (H _ f hf).1
  have hr : projectedRank M f = j := h.self_of_nhds.1
  haveI : Subsingleton (Vec j) := by rw [← hr,h₀];infer_instance
  filter_upwards [h] with t ht
  obtain ⟨b,_,he,_,hv⟩ := ht.2.2.2
  filter_upwards [hv] with y hy hm
  rw [← hy hm,Subsingleton.elim (select s (f y)) (select s (f t)),he]

/-- The conclusion handles any countable set of observations,
including the rational matrix tuples in a fixed complex marking. -/
theorem ArithmeticLeaves.countable_of_zero (H : ArithmeticLeaves C M)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f t i)) (h₀ : projectedRank M f = 0)
    {E : Set Y} (hE : E.Countable) :
    ∃ T : Set (Vec q), T.Countable ∧ ∀ᶠ t in 𝓝 0, M t ∈ E → f t ∈ T := by
  let U := {t | ∀ᶠ y in 𝓝 t, M y = M t → f y = f t}
  let F := fun w => {t | t ∈ U ∧ M t = w}
  have hc (w) : (f '' F w).Countable := by
    apply Exceptions.countable_of_near
    intro t ht
    refine ⟨{f t},countable_singleton _,?_⟩
    filter_upwards [ht.1] with y hy h
    exact hy (h.2.trans ht.2.symm)
  refine ⟨⋃ w ∈ E, f '' F w,hE.biUnion (fun w _ => hc w),?_⟩
  filter_upwards [H.rank_zero_near hf h₀] with t ht he
  exact mem_iUnion₂.mpr ⟨M t,he,t,⟨ht,rfl⟩,rfl⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
