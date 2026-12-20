import ZilberPink.SpinBiCompare
import ZilberPink.SpinCrossMatch
import ZilberPink.SpinDriftPersist

/-!
# A mixed rational matching persists when a normalized field variation moves the site
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

open AffineLine PlaneVariation
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

theorem persists {ι : Type} [Fintype ι] (K : Blocks W ι) (hw : W.weight = 0) (j k : ι)
    (ht : ∀ᶠ t in 𝓝 x, (K.part j).Good W i a H v t) (hs : ∀ᶠ t in 𝓝 x, (K.part k).Good W i b H' w t)
    (hd : δ x ≠ 0) (hF : ∀ᶠ t in 𝓝 x, AtSite W i F t ∧ Sample δ F (fun _ => 0) t)
    (hA : ∀ l, (K.part l).Traceless (discrepancy δ F (fun _ => 0) x))
    (hD : Neutral (K.part j).Q v ((K.part j).proj.l ∘ discrepancy δ F (fun _ => 0)) x)
    (hE : Neutral (K.part k).Q w ((K.part k).proj.l ∘ discrepancy δ F (fun _ => 0)) x)
    (he : Cross.Similarity (K.part j).Q (K.part k).Q R) (hm : Cross.Match v w R.l x x) :
    ∀ᶠ t in 𝓝 x, Cross.Match v w R.l t t := by
  let D := discrepancy δ F (fun _ => 0)
  let N := insert (K.part j) (K.part k) R.l
  have hh := Cross.clean_eq (D:=(K.part j).proj.l ∘ D) (E:=(K.part k).proj.l ∘ D) (x:=x) (y:=x)
    (comparison hw ht hs hF hD hE he hm)
  have hz (l) : Pin.clean ((K.part l).proj.l ∘ D) x = (K.part l).proj.l (D x) := by
    simp only [Pin.clean,Pin.scalar,Function.comp_apply,D,(hA l).2,zero_div,zero_smul,sub_zero]
  rw [hz,hz] at hh
  have hc : D x * N = N * D x := insert_action K hA j k hh
  have hr : δ.mat N = 0 := by
    ext u l
    obtain ⟨q,hq⟩ := rational_of_fixed (x:=N u l) (fun σ=>congrFun (congrFun (rational _ _ R σ) u) l)
    change δ (N u l) = 0
    rw [←hq];exact δ.kills (isAlgebraic_algebraMap q)
  have h₀ : D x * N + δ.mat N - N * D x = (0:ℂ) • N := by rw [hr,add_zero,hc,sub_self,zero_smul]
  have hstep (t) (hf : AtSite W i F t ∧ Sample δ F (fun _ => 0) t) :
      FilteredLine.upper W.label (bridge F N t t) ↔
        ∀ q, MapsTo N.mulVec (step W.label (W.H i (line P t)) q) (step W.label (W.H i (line P t)) q) := by
    rw [bridge_filtered _ hf.2.det]
    simp only [hf.1.2.2]
  have hB := (W.polarized _ _ hF.self_of_nhds.1.2.1).basis
  have hp := hF.self_of_nhds.2.upper_germ hd ⟨0,h₀⟩ ((hstep x hF.self_of_nhds).mpr
    ((intertwines ht.self_of_nhds hs.self_of_nhds he hm).maps_step hB hB))
  filter_upwards [hp,hF,ht,hs] with t h₁ h₂ h₃ h₄
  simpa only [N,restrict_insert] using restricts h₃ h₄ ((hstep t h₂).mp h₁ 1)
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks
