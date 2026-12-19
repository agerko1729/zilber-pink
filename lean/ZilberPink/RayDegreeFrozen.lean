import ZilberPink.RayDegreeGroup
import ZilberPink.RayDegreeCrossing

/-!
# Frozen contributions from all first excessive faces sum to zero
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k : ℕ} {A : Type*} (S : Finset A) (p : A → Ex k) (g : Index k → A → ℂ)
  {Y : Fin k → ℝ} {ν : Index k → ℤ} {T : List (Index k)} {v : ℕ → ℝ}

def frozen (g : Index k → A → ℂ) (a : A) : Option (Index k) → ℂ
  | none => 0
  | some I => g I a

/-- Earlier degree tests use subsets of the face in question. Thus a
    whole fiber of the restricted exponent is removed at once. -/
theorem frozen_sum (ht : T.Pairwise (· ⊆ ·)) (hv : Tendsto v atTop atTop)
    (h : ∀ a ∈ S, ∀ I, crossing ν (p a) T = some I → rays S p (g I) Y I (ν I) v) :
    value S p (fun a => frozen g a (crossing ν (p a) T)) Y = 0 := by
  classical
  let e (a : A) := (crossing ν (p a) T).map fun I => (I,cut I (p a))
  rw [value,← Finset.sum_fiberwise_of_maps_to (g := e) (t := S.image e)
    (fun a ha => Finset.mem_image_of_mem e ha)]
  refine Finset.sum_eq_zero fun t ht' => ?_
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht'
  cases hc : crossing ν (p b) T with
  | none =>
    refine Finset.sum_eq_zero fun a ha => ?_
    have hh := (Finset.mem_filter.mp ha).2
    cases he : crossing ν (p a) T <;> simp [e,he,hc,frozen] at hh ⊢
  | some I =>
    have he : S.filter (fun a => e a = e b) = S.filter (fun a => cut I (p a) = cut I (p b)) := by
      apply Finset.filter_congr
      intro a _
      constructor
      · cases hq : crossing ν (p a) T with
        | none => simp [e,hq,hc]
        | some J =>
          simp only [e,hq,hc,Option.map_some,Option.some.injEq,Prod.mk.injEq]
          rintro ⟨rfl,hh⟩
          exact hh
      intro hh
      simp only [e,hc,crossing_eq ht hc hh.symm,Option.map_some,hh]
    rw [he]
    refine Eq.trans ?_ (cancellation hv (h b hb I hc) (cut I (p b))
      (by rw [cut_deg]; exact (crossing_spec hc).2))
    exact Finset.sum_congr rfl fun a ha => by rw [crossing_eq ht hc (Finset.mem_filter.mp ha).2.symm,frozen]
end
end ZilberPink.Coordinates.JointCusp.RayDegree
