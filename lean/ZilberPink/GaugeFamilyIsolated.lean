import ZilberPink.GaugeFamilyOpen

/-!
# Zero projected rank and isolated projected levels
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

open FreeCoordinates

theorem ArithmeticLeaves.rank_zero (H : ArithmeticLeaves C M)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f t i)) :
    projectedRank M f = 0 ↔ ∀ᶠ t in 𝓝 0, M t = M 0 → f t = f 0 := by
  obtain ⟨j,s,A,_,h⟩ := (H _ f hf).1
  obtain ⟨hr,_,_,b,hb,he,hu,hv⟩ := h.self_of_nhds
  change projectedRank M f = j at hr
  rw [hr]
  constructor
  · intro h₀
    haveI : Subsingleton (Vec j) := by rw [h₀];infer_instance
    filter_upwards [hv] with y hy hm
    rw [← hy hm,Subsingleton.elim (select s (f y)) (select s (f 0)),he]
  intro hh
  have ht := hb.continuousAt.tendsto
  rw [he] at ht
  have hd : ∀ᶠ y in 𝓝 (select s (f 0)), y = select s (f 0) := by
    filter_upwards [hu,ht.eventually hh] with y he hh
    exact he.2.symm.trans (congrArg _ (hh he.1))
  by_contra hn
  haveI : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨z,he,hz⟩ := ((hd.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ z in 𝓝[≠] (select s (f 0)), z ≠ select s (f 0) from self_mem_nhdsWithin)).exists
  exact hz he

theorem dimension_le {z : Vec q} (D : Specialization.Chart z k) : k ≤ q := by
  have he : ∀ᶠ u in 𝓝 0, retract D (D.g u) = u := D.coords.mono fun u hu => by
    rw [retract,hu,add_sub_cancel_left]
  have ha : AnalyticAt ℂ (retract D) z := ((select D.idx).analyticAt _).sub analyticAt_const
  exact (inverse_in_dimension D.analytic ha D.center he).1

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
