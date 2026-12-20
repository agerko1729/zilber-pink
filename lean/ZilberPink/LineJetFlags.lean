import ZilberPink.LineJetState
import ZilberPink.OGChange

/-! The jet modules of the coordinate filtration in a normalized horizontal frame. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates Filter Matrix OrbitDescent OrbitDescent.Jet
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} (a : Fin r → ℤ) {x : ℂ} {A B : FilteredLine.Data r}

abbrev Slots (j : Fin r) := {i : Fin r // a j ≤ a i}
def size (j : Fin r) := Fintype.card (Slots a j)
def index (j : Fin r) : Fin (size a j) ≃ Slots a j := (Fintype.equivFin _).symm

namespace Flow

variable (F : Flow A x) (G : Flow B x)

def flag (j : Fin r) : Jet.Frame r (size a j) :=
  fun t i k => F.reverse t i (index a j k).val

theorem entries (j : Fin r) : AnalyticEntries (F.flag a j) := fun i k =>
  analytic_entry F.analytic_reverse i (index a j k).val

theorem independent (j : Fin r) : LinearIndependent ℂ (F.flag a j 0).col :=
  (linearIndependent_cols_of_det_ne_zero (show (F.reverse 0).det ≠ 0 by simp)).comp _
    (Subtype.val_injective.comp (index a j).injective)

theorem independent_jets (j : Fin r) (l : ℕ) : LinearIndependent ℂ (jetMatrix (F.flag a j) l).col :=
  (independent_columns (F.entries a j) (F.independent a j)).comp _ finProdFinEquiv.symm.injective

def flagTensor (j : Fin r) (l : ℕ) := pluckerLine (jetMatrix (F.flag a j) l)

theorem flagTensor_ne_zero (j : Fin r) (l : ℕ) : F.flagTensor a j l ≠ 0 :=
  (pluckerLine_ne_zero_iff _).mpr (F.independent_jets a j l)

theorem flagTensor_conjugate {σ : ArithmeticAut} (h : ConjugateODE σ.toRingEquiv F.state G.state)
    (j : Fin r) (l : ℕ) : OrbitDescent.conjugate σ (F.flagTensor a j l) = G.flagTensor a j l := by
  have hk : ConjugateDerivatives σ (F.flag a j) (G.flag a j) :=
    fun n i k => RationalPair.iterated (F.reverse_pair G σ i (index a j k).val) h n
  rw [flagTensor,flagTensor,← pluckerLine_conjugate,hk.matrix (F.entries a j) (G.entries a j)]

theorem own (j : Fin r) (t : ℂ) : (F.reverse t).col j ∈ (F.flag a j t).mulVecLin.range := by
  let k := (index a j).symm ⟨j,le_rfl⟩
  refine ⟨Pi.single k 1,?_⟩
  change (F.flag a j t).mulVec _ = _
  rw [mulVec_single_one]
  ext i
  simp only [Matrix.col_apply,flag,k,Equiv.apply_symm_apply]

theorem annihilate {i j : Fin r} (hij : a i < a j) :
    ∀ᶠ t in 𝓝 0, ∀ v ∈ (F.flag a j t).mulVecLin.range, F.direct t i ⬝ᵥ v = 0 := by
  filter_upwards [F.direct_eq] with t ht
  have he (k : Fin (size a j)) : (F.direct t * F.flag a j t) i k = 0 := by
    change (F.direct t * (F.direct t)⁻¹) i (index a j k).val = 0
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1),Matrix.one_apply,if_neg]
    exact fun hk => (hij.trans_le (index a j k).property).ne (congrArg a hk)
  rintro _ ⟨v,rfl⟩
  change (F.direct t).mulVec ((F.flag a j t).mulVec v) i = 0
  rw [mulVec_mulVec]
  simp [mulVec,dotProduct,he]

theorem upper_of_jets {M : Mat r} (hM : M.det ≠ 0)
    (h : ∀ j l, LineMoves (F.flagTensor a j l) (G.flagTensor a j l) M) :
    ∀ᶠ t in 𝓝 x, upper a (DiskFlow.connect F.U G.U M t) := by
  apply untranslate
  change ∀ᶠ t in 𝓝 0, ∀ i j, a i < a j → (G.direct t * M * F.reverse t) i j = 0
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : a i < a j
  swap
  · exact .of_forall fun _ ht => (hij ht).elim
  let v := fun t => (F.reverse t).col j
  let w := fun t => M.mulVec (v t)
  have hv : AnalyticAt ℂ v 0 := analyticAt_pi_iff.mpr fun k => analytic_entry F.analytic_reverse k j
  have hw : AnalyticAt ℂ w 0 := analytic_action analyticAt_const hv
  have hd := analyticAt_pi_iff.mpr fun k => analytic_entry G.analytic i k
  have hj (l) : truncate l w ∈ jetSpace l (G.flag a j) := by
    have he := (lineMoves_plucker_iff (F.independent_jets a j l) (G.independent_jets a j l) hM).mp (h j l)
    rw [range_jetMatrix (F.entries a j) (F.independent a j),range_jetMatrix (G.entries a j) (G.independent a j)] at he
    rw [← he]
    exact ⟨truncate l v,⟨v,hv,.of_forall (F.own a j),rfl⟩,(truncate_mulVec M hv l).symm⟩
  filter_upwards [jet_annihilator hd hw (G.annihilate a hij) hj] with t ht _
  rw [mul_assoc]
  exact ht

end Flow
end
end ZilberPink.Fuchsian.FilteredLine.LineJet
