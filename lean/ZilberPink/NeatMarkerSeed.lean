import ZilberPink.NeatMarkerGroup
import ZilberPink.NeatMarkerSlopes
import ZilberPink.BBTModularCoordinate
import ZilberPink.MTListSingle

/-! Choices of elliptic factors can be made before restricting the base. -/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates Function
noncomputable section

structure Seed where
  r : ℕ
  a : Fin r → ℤ
  H : Mat r

def seed {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (W : WeightedVariation M 1) (x : X) : Seed := ⟨W.r,W.V.label,W.V.H x x⟩

def prepend (t : ℂ) (P : Seed) : Seed :=
  ⟨2+P.r,Fin.append UpperCharts.label P.a,HodgeSum.block (UpperCharts.splitting (slope t)) P.H⟩

def expand (L : List ℂ) (P : Seed) : Seed := L.foldr prepend P

def Good : List ℂ → Seed → Prop
  | [], _ => True
  | t :: L, P => Good L P ∧ FreeAxis (joint (expand L P).a (expand L P).H (slope t))

theorem expand_basis (L : List ℂ) (P : Seed) (hP : P.H.det ≠ 0)
    (h : ∀ t ∈ L, lam t ≠ 0 ∧ lam t ≠ 1) : (expand L P).H.det ≠ 0 := by
  induction L with
  | nil => exact hP
  | cons t L ih =>
    obtain ⟨h₀,h₁⟩ := h t (List.mem_cons_self)
    exact joint_basis (ih fun u hu => h u (List.mem_cons_of_mem t hu))
      ((Patch.pick _).positive_value (Patch.covers h₀ h₁))

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {ι : Type}
  (W : WeightedVariation M 1) (A : ι → Parameter M)

def pack (L : List ι) : WeightedVariation M 1 :=
  WeightedVariation.sum (L.map (fun i => (A i).weighted) ++ [W])

abbrev enlarge [Fintype ι] : WeightedVariation M 1 := pack W A Finset.univ.toList

theorem pack_nil : pack W A [] = W := WeightedVariation.sum_singleton W

theorem pack_cons (i : ι) (L : List ι) :
    pack W A (i :: L) = (A i).weighted.plus (pack W A L) := rfl

theorem seed_pack (s : ι → ℂ) (x : X) (h : ∀ i, (A i).f x = lam (s i)) (L : List ι) :
    seed (pack W A L) x = expand (L.map s) (seed W x) := by
  induction L with
  | nil => rw [pack_nil]; rfl
  | cons i L ih =>
    change seed ((A i).weighted.plus (pack W A L)) x = prepend (s i) (expand (L.map s) (seed W x))
    rw [← ih]
    unfold prepend slope
    rw [← h i]
    rfl

end
end ZilberPink.Legendre.NeatMarker
