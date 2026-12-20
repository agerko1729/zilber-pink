import ZilberPink.FirstMonodromyComparison
import ZilberPink.FirstMonodromyPreserve

/-!
# Moving tests agree under a horizontal change of frame
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PathCover Matrix
variable {P D : Finset ℂ} {x : punctured P} {S : Set (Path x x)} {L N : Mat r}

theorem MovingTests.return_comparison (hs : MovingTests D x S)
    (ha : AnalyticOnNhd ℂ A (punctured D)) (hb : AnalyticOnNhd ℂ B (punctured D))
    (hL : L.det ≠ 0) (hN : N.det ≠ 0)
    (hF : Horizontal D A B F) (he : F x.val * L = N) :
    ∀ γ ∈ S, returnMatrix A γ L = returnMatrix B γ N := by
  obtain ⟨v,f,hx,hg,hf⟩ := hs
  have hv : F v.val = N * L⁻¹ := by
    rw [hx,← he,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),mul_one]
  have hd : (F v.val).det ≠ 0 := fun hn => hN (by rw [← he,← hx,det_mul,hn,zero_mul])
  have ht := (hg.return_eq_iff_comparison ha hb hL hN).mpr ⟨F,hF,hv,horizontal_det ha hb hF v hd⟩
  intro γ hγ
  have hk (A : ℂ → Mat r) (L : Mat r) : returnMatrix A (f γ) L = returnMatrix A γ L :=
    congrFun (framedReturn_eq_of_path (hf γ hγ) (fun t : ℂ × ℂ => A t.2) (fun _ => L)) 0
  rw [← hk A L,← hk B N]
  exact ht _ (mem_image_of_mem f hγ)

theorem form_of_comparison {T Q U : Mat r} (he : T * L = N) (hq : T.transpose * Q * T = U) :
    L.transpose * U * L = N.transpose * Q * N := by
  rw [← he,← hq,transpose_mul]
  simp only [mul_assoc]

end Infinitesimal
end
end ZilberPink.Fuchsian
