import ZilberPink.HodgeExceptionIndex

/-!
# Excluding isolated projections simultaneously for every variation and presentation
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

variable {b : ℕ} {Y : Space d P.card} {Z T : PolMat r} {u : Vec q} {L : Mat r}
    {D : Specialization.Chart (pack (allData Y (numbered P) b Z T u) L) n}
    [Fintype S] (H : HodgeChart D (primary d P.card b q) (universalQ d P.card b q) (universalB d P.card b q)
      (polesOf d P.card b q) e V x N S)

theorem aux_center (D : Specialization.Chart (pack (allData Y (numbered P) b Z T u) L) n) :
    aux d P.card b q (source D 0) = u := by
  rw [source,Function.comp_apply,D.center,base_pack,aux_read]

theorem aux_regular (D : Specialization.Chart (pack (allData Y (numbered P) b Z T u) L) n) (i : Fin q) :
    RegularOverAlgebraics D.g (fun t => aux d P.card b q (source D t) i) :=
  FrameTuple.regular_base _ _ _ _

theorem rank_pos (hx : IsAlgebraic ℚ x.val) (hu : u ∉ isolatedTuples q) :
    0 < H.rank (aux d P.card b q) := by
  apply Nat.pos_of_ne_zero
  intro hr
  apply hu
  apply isolated_subset d P.card b q e hx
  let y := pack (allData Y (numbered P) b Z T u) L
  refine ⟨unmark N y,⟨P,x,V,y,n,D,N,S,inferInstance,H,rfl,rfl,aux_regular D,hr⟩,?_⟩
  simp only [Function.comp_apply,unmark,preserves_base,y,base_pack,aux_read]

/-- Repeating the ordered poles among the auxiliary coordinates
ensures that a specialization of the latter moves the given ends. -/
theorem deleted_eq (s : Fin P.card → Fin q) (hs : u ∘ s = numbered P) :
    ∀ᶠ t in 𝓝 0, H.deleted t = Finset.univ.image (aux d P.card b q (source D t) ∘ s) := by
  let f := aux d P.card b q
  let v := polesOf d P.card b q
  have h₀ : v (source D 0) = f (source D 0) ∘ s := by
    change (v ∘ source D) 0 = aux d P.card b q (source D 0) ∘ s
    rw [aux_center,hs]
    exact poles_center D
  have hi (i : Fin P.card) : ∀ᶠ t in 𝓝 0, v (source D t) i = f (source D t) (s i) :=
    ((regular_sub (H.poles i) (aux_regular D (s i))).eventually_zero D.relations
      (sub_eq_zero.mpr (congrFun h₀ i))).mono fun _ ht => sub_eq_zero.mp ht
  filter_upwards [eventually_all.mpr hi] with t ht
  exact congrArg (fun w => Finset.univ.image w) (funext ht)

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
