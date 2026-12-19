import ZilberPink.OrbitLineSaving
import ZilberPink.OrbitPacketsScale
import ZilberPink.ProjectPacketAffine

/-!
# Unconditional strict returns for one independent coordinate
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns LineApprox.LocalPacket.Cluster
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b c : ℕ} {E : CoeffField} {P : PrimeChart.Spec q} {C : CoordinateCover π b}

theorem cofinite_principal {d : ℕ} (hd : d = 1) (p : DiskObstruction.ZPoly d) (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in cofinite, (fun _ => z) ∈ principal p := by
  subst d
  let f := specializeHead (d:=0) (DiskObstruction.cast 1 p) 0
  have he (z : ℂ) : MvPolynomial.eval (fun _ => z) (DiskObstruction.cast 1 p) = f.eval z := by
    rw [show (fun _ : Fin 1 => z) = Fin.cons z (0 : Vec 0) from funext (Fin.cases rfl (fun i => Fin.elim0 i))]
    exact MvPolynomial.eval_eq_eval_mv_eval' ..
  have hn : f ≠ 0 := by
    obtain ⟨v,-,hv⟩ := depth_nonempty 0 1 hp
    intro h
    apply hv
    rw [show v = (fun _ => v 0) from funext fun i => congrArg v (Subsingleton.elim i 0),he,h,Polynomial.eval_zero]
  filter_upwards [(Polynomial.finite_setOf_isRoot hn).compl_mem_cofinite] with z hz
  exact fun h => hz ((he z).symm.trans h)

theorem disk_returns_line (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hk : g < κ) (hd : dimension N.s = 1) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ),
      ∀ (F : N.FineSheet a j (fineRadius u κ a)) (q : ℕ) (E : CoeffField) [NumberField E], Gaussian.field ≤ E →
        (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ∀ (π : Fin n → Fin q) (P : PrimeChart.Spec q) (b : ℕ) (C : CoordinateCover π b)
          (hb : Set.MapsTo F.lift (ball (x a ∘ j) (fineRadius u κ a)) C.base),
            C.OverField E P → C.base ⊆ PrimeChart.locus (N.prime a) →
            ∀ U : Set (Vec (dimension N.s)), (∀ᶠ z : ℂ in cofinite, (fun _ => z) ∈ U) →
              ∀ i₀ : F.labels C hb, F.DiskSaving E (F.sheets C hb) π (ball (x a ∘ j) (fineRadius u κ a) ∩ U)
                b (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  let i : Fin (dimension N.s) := ⟨0,by omega⟩
  obtain ⟨ε,δ,he,hh,h⟩ := N.exists_witness_returns hu hm hj hk hd i
  obtain ⟨D,_,hdeg⟩ := N.exists_fineDegree hu hm hj hk
  refine ⟨ε,δ,he,hh,?_⟩
  filter_upwards [h,hdeg] with a h hdeg F q E fE hE he π P b C hb hs hbase U hU i₀
  letI := fE
  have hW := F.line_witness hd i hb hs (hdeg.2.coverControl F le_rfl hbase) hE
  obtain ⟨B,hB⟩ := ConjugateSet.avoid_finite E hU
  obtain ⟨m,k,S,hk,hS,hC⟩ := h F E hE he q _ hW B
  exact F.saving_of_line hd i hb hs hC (U:=ball (x a ∘ j) (fineRadius u κ a) ∩ U)
    (fun z hz => ⟨FineSheet.line_mem hd i (hC.2 z hz).1,hB hS hk z hz⟩) i₀

end
end ZilberPink.Precision.Locus.MaximalSystem
