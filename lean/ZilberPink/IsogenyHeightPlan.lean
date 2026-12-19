import ZilberPink.IsogenyHeightClass
import ZilberPink.IsogenyHeightMarking
import ZilberPink.IsogenyHeightHermite

/-!
# One reference factor for each rational period class

Quadratic period factors admit their own reduced markings. In
each other class choose a single original marking as reference
and independently reduce all the isogenies from that marking.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open MatrixGroups UpperCharts Factors

variable {I : Type} (u : I → ℂ)

def Control (b : ℕ) : Prop :=
  (∀ i, QuadraticSlope (u i) → ∃ m ≤ b, u i ∈ Points m) ∧
    ∀ i j, ¬QuadraticSlope (u i) → Related (u i) (u j) → BoundedMatch (u i) (u j) b

def periodClass (i : I) : {s : Set I // s.Nonempty} :=
  ⟨{k | Related (u i) (u k)},i,Related.refl _⟩

def primary (i : I) : I := (periodClass u i).property.choose

theorem primary_related (i : I) : Related (u i) (u (primary u i)) := (periodClass u i).property.choose_spec

theorem primary_eq {i j : I} (h : Related (u i) (u j)) : primary u i = primary u j := by
  have he : periodClass u i = periodClass u j := Subtype.ext ((same_class_iff u i j).mpr h)
  exact congrArg (fun c : {s : Set I // s.Nonempty} => c.property.choose) he

theorem primary_idem (i : I) : primary u (primary u i) = primary u i := primary_eq u (primary_related u i).symm

variable {u} {r : ℕ} {a : Fin r → ℤ} {H : Mat r} {b : ℕ} (P : Decomposition a H u)

def Plans (g : I → SL(2,ℤ)) (c : ℕ) : Prop := ∀ j,
  (QuadraticSlope (u j) → ∀ l m, Entry ((modularChange (g j)).act (grade 1 label (splitting (u j))) l m) c) ∧
  (¬QuadraticSlope (u j) → ∀ T ∈ P.J, ∀ U : MatZ, Entries U 1 →
    (P.q (primary u j)).l T = U.map (Int.castRingHom ℂ) →
      ∀ l m, Entry ((modularChange (g j)).act ((P.q j).l T) l m) c)

theorem exists_plan (hc : Control u b) : ∃ g, Plans P g (4*b^2) := by
  let A := fun j (t : SL(2,ℤ)) =>
    (QuadraticSlope (u j) → ∀ l m, Entry ((modularChange t).act (grade 1 label (splitting (u j))) l m) (4*b^2)) ∧
      (¬QuadraticSlope (u j) → ∀ T ∈ P.J, ∀ U : MatZ, Entries U 1 →
        (P.q (primary u j)).l T = U.map (Int.castRingHom ℂ) →
          ∀ l m, Entry ((modularChange t).act ((P.q j).l T) l m) (4*b^2))
  suffices ∀ j, ∃ t, A j t by
    choose g hg using this
    exact ⟨g,hg⟩
  intro j
  by_cases hq : QuadraticSlope (u j)
  · obtain ⟨m,hm,d,e,f,h⟩ := hc.1 j hq
    obtain ⟨g,x,y,z,he,hx,hy,hz⟩ := h.exists_reduced
    let E := modularChange g
    have hB := polarized h.upper
    have hD := hB.of_rational_isometry hB E (modularChange_isometry g)
    have hr : E.act (grade 1 label (splitting (u j))) = grade 1 label (splitting (frac g (u j))) :=
      (E.act_grade 1 hB.basis hD.basis (fun _ => (columnSpace_mul ..).symm)).trans (modularChange_grade g h.upper)
    refine ⟨g,fun _ l k => ?_,fun hn => (hn hq).elim⟩
    rw [hr]
    exact (entry_of_cost (he.grade_bound hx hy hz) l k).mono
      (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hm 2))
  have hr := (primary_related u j).symm
  obtain ⟨g,hg⟩ := exists_small_marking P (hc.2 _ _ (P.related_active hq hr) hr)
  exact ⟨g,fun h => (hq h).elim,fun _ => hg⟩

end
end ZilberPink.Legendre.IsogenyHeight
