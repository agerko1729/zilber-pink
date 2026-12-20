import ZilberPink.TraceEvidenceCell
import ZilberPink.TraceEvidenceSegment

/-!
# Analytic gluing tested at one point per overlap
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Cell

theorem along (C : Cell P A) (hB : AnalyticOnNhd ℂ B (punctured P))
    (hF : ∀ t ∈ C.disk, SolvesAt A B F t) {b : ℂ} (hb : b ∈ C.disk) :
    moment C.U B C.a b = pull (C.U b) (F b) - pull (C.U C.a) (F C.a) := by
  have hm (s : ℝ) (hs : s ∈ Icc 0 1) := path_mem (convex_ball _ _) C.mem hb hs
  exact moment_eq (fun s hs => C.fund _ (hm s hs)) (fun s hs => (hB _ (C.avoids (hm s hs))).continuousAt)
    (fun s hs => hF _ (hm s hs))

theorem agree {G : ℂ → Mat r} (C D : Cell P A) (hB : AnalyticOnNhd ℂ B (punctured P))
    (hF : ∀ t ∈ C.disk, SolvesAt A B F t) (hG : ∀ t ∈ D.disk, SolvesAt A B G t)
    {a : ℂ} (ha : a ∈ C.disk ∩ D.disk) (he : F a = G a) : EqOn F G (C.disk ∩ D.disk) := by
  intro b hb
  have hm (s : ℝ) (hs : s ∈ Icc 0 1) := path_mem ((convex_ball _ _).inter (convex_ball _ _)) ha hb hs
  have hu (s : ℝ) (hs : s ∈ Icc 0 1) := C.fund _ (hm s hs).1
  have h (s : ℝ) (hs : s ∈ Icc 0 1) := (hB _ (C.avoids (hm s hs).1)).continuousAt
  have hf := moment_eq hu h (fun s hs => hF _ (hm s hs).1)
  have hg := moment_eq hu h (fun s hs => hG _ (hm s hs).2)
  rw [he,hg] at hf
  exact pull_injective (C.fund b hb.1).1 (sub_left_inj.mp hf.symm)

end Cell
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
