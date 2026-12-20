import ZilberPink.TensorMotionBlock
import ZilberPink.TensorMotionPieces
import ZilberPink.EllipticMotionZero

/-!
# Joint coefficient families for systems with integral conjugate traces
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix AffineLine PathCover Infinitesimal ConjugateReturn HodgeSum Tannakian PlaneVariation LogDegree Equations.Filtered
namespace MovingSystem
variable {P : Finset ℂ} {x : punctured P} {r s : ℕ} (S : MovingSystem x r) (T : MovingSystem x s)
local notation "G" => FundamentalGroup (punctured P) x

open ScottMotion

theorem pieces {A : ℂ → Mat r} {V : Variation (model P) r} {d : Fin r → ℤ}
    (C : Realization V A) (h : NormalSplit P A d) (hV : OmitsDisks V x) :
    (ofRealization x C h).Pieces := by
  let R := ofRealization x C h
  apply pieces_of_integral
  intro a
  obtain ⟨e,_,_,L,hL,he⟩ := (CharacterSlide.omitsDisks_iff_matches C h x).mp hV a.σ a.y a.mark
  let f := a.e.loops.trans e.loops.symm
  let ρ : IntegralRep x r := ⟨R.betti.comp f.toMonoidHom,fun g => R.integral_entry (f g)⟩
  refine ⟨ρ,L,fun g => ?_⟩
  have hh : moved C h a.σ e (f g) = R.actedRep a g :=
    congrArg (returnRep (analytic_image h a.σ) a.y (initial_map_det x C a.σ)) (e.loops.apply_symm_apply _)
  have ht := he (f g)
  rw [hh,←betti_eq x C h] at ht
  change R.actedRep a g = L * R.betti (f g) * L⁻¹
  rw [←ht,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),mul_one]

theorem plus_fg {B : Type} {t : B → AdjointMotion.Transport x} (hS : S.CoefficientsFG t) (hT : T.CoefficientsFG t) : (S.plus T).CoefficientsFG t := by
  have hz : (Submodule.span ℂ (range fun _ : B => fun _ : G => (0:ℂ))).FG :=
    Submodule.fg_span ((finite_singleton (fun _ : G => (0:ℂ))).subset (by rintro _ ⟨_,rfl⟩;rfl))
  rintro ⟨b,i,j⟩
  change (Submodule.span ℂ (range fun σ g => (S.plus T).actedRep (t σ) (if b then g else g⁻¹) i j)).FG
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [plus_acted,block_ll,block_lr,block_rl,block_rr]
  · exact hS (b,_,_)
  · exact hz
  · exact hz
  · exact hT (b,_,_)

theorem plus_pieces (hS : S.Pieces) (hT : T.Pieces) : (S.plus T).Pieces := by
  obtain ⟨I,hi,c,hc⟩ := hS
  obtain ⟨J,hj,d,hd⟩ := hT
  letI := hi
  letI := hj
  refine ⟨I × J,inferInstance,fun a => (c a,d a),?_⟩
  intro i B t ht
  exact S.plus_fg T (hc _ t fun b => congrArg Prod.fst (ht b)) (hd _ t fun b => congrArg Prod.snd (ht b))

theorem left_le_plus : coefficients S.betti ≤ coefficients (S.plus T).betti := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨b,i,j⟩,rfl⟩
  have he : entry S.betti (b,i,j) = entry (S.plus T).betti (b,Fin.castAdd s i,Fin.castAdd s j) := by
    funext g
    simp only [Tannakian.entry,plus_betti,block_ll]
  rw [he]
  exact entry_mem _ _

theorem right_le_plus : coefficients T.betti ≤ coefficients (S.plus T).betti := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨b,i,j⟩,rfl⟩
  have he : entry T.betti (b,i,j) = entry (S.plus T).betti (b,Fin.natAdd r i,Fin.natAdd r j) := by
    funext g
    simp only [Tannakian.entry,plus_betti,block_rr]
  rw [he]
  exact entry_mem _ _


end MovingSystem
end
end ZilberPink.Fuchsian
