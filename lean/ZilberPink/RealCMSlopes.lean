import ZilberPink.RealCMMainDirection
import ZilberPink.RealCMSupport

/-!
# Finiteness from algebraic slopes of the real directions at infinity
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Factors ModelObj TriangleCusp AffineLine
variable {k : ℕ} {Y : Subvariety (power k).X}

open MvPolynomial

/-- The first alternative rules out a direction by a single
ratio different from one. The second forces all but at most one original
coordinate to coincide with the principal one. -/
def Linked (v : Vec k) (j : Fin k) : Prop :=
  (∃ i, ∃ a : ℂ, IsAlgebraic ℚ a ∧ v j = a*v i ∧ a ≠ 1) ∨
  (∃ i, ∀ l ≠ i, ∃ a : ℂ, IsAlgebraic ℚ a ∧ v j = a*v l)

def LinkedDirections (E : Set (Poly k)) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (v : Vec k) (j : Fin k), (∀ i, (v i).im = 0) → v j ≠ 0 →
    (∀ p ∈ E, eval v ((leading p).map σ.toRingHom) = 0) → Linked v j

theorem LinkedDirections.finite_off_two {E : Set (Poly k)} (h : LinkedDirections E) :
    (simultaneous {v ∈ zeros E | ¬TwoValues v}).Finite := by
  by_contra hn
  obtain ⟨σ,j,v,hv,hj,he,w,hw,hp⟩ := oblique_direction hn (fun _ h => h.1)
  rcases h σ v j hv hj he with ⟨i,a,ha,he,hne⟩ | ⟨i,hi⟩
  · exact hne (hp i a ha he).1
  apply hw.2
  refine ⟨i,j,fun l => ?_⟩
  by_cases hl : l = i
  · exact Or.inl (congrArg w hl)
  obtain ⟨a,ha,he⟩ := hi l hl
  exact Or.inr (hp l a ha he).2.symm

theorem finite_optima_of_slopes {E : Set (Poly k)} (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x ∈ zeros E)
    (h : LinkedDirections E) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  finite_of_two_support hd hi h.finite_off_two

theorem rational_hypersurface_of_slopes (hd : (k:ℤ) ≤ sdim Y + 1) (p : Poly k)
    (hi : ∀ x ∈ (Y : Set (power k).X), eval (js (origin.slot line k) x) p = 0)
    (hr : ∀ i, ∃ q : ℚ, (q:ℂ) = (leading p).coeff i)
    (hv : ∀ (v : Vec k) j, (∀ i, (v i).im = 0) → v j ≠ 0 → eval v (leading p) = 0 → Linked v j) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  apply finite_optima_of_slopes (E:={p}) (defect_hypersurface hd)
  · rintro x hx _ rfl
    exact hi x hx
  intro σ v j h hj he
  have ht : (leading p).map σ.toRingHom = leading p := by
    ext i
    obtain ⟨q,hq⟩ := hr i
    rw [coeff_map,←hq,map_ratCast]
  exact hv v j h hj (ht ▸ he _ (mem_singleton _))
end
end ZilberPink.Legendre.RealCM
