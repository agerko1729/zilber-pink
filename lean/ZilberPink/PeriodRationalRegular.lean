import ZilberPink.PeriodRationalGeneric
import ZilberPink.PeriodRationalMoments
import ZilberPink.AffineTarget
import ZilberPink.GOCoordinates

/-!
# Regular coordinates for finite algebraic fibers

After restriction to a nonempty Zariski open, the polynomial
moments of each fiber give regular coordinates in projective
space. Their equality detects equality of fibers.
-/

namespace ZilberPink.AffineTest

open Coordinates Set MvPolynomial

noncomputable section

def count (n B : ℕ) : ℕ := Fintype.card (Fin n → Fin (B+1))

variable {n B : ℕ}

def code (B : ℕ) (F : Finset (Vec n)) : Ambient.Space (count n B+1) :=
  Ambient.embed (moments B F ∘ (Fintype.equivFin _).symm)

theorem code_eq_iff {S T : Finset (Vec n)} (hS : S.card ≤ B) : code B S = code B T ↔ S = T := by
  refine ⟨fun he => eq_of_moments hS ?_,congrArg _⟩
  have ht := Ambient.embed_injective he
  funext j
  simpa using congrFun ht (Fintype.equivFin _ j)

variable {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m : ℕ} {M : ProjectiveModel Y m}

theorem regular_code {S : Set (Fin m ⊕ Fin n → ℂ)} (hS : Test S) (F : Y → Finset (Vec n))
    (hB : ∀ x, (F x).card ≤ B) (he : ∀ j x, M.rep x j ≠ 0 → fiber S (M.chart j x) = ↑(F x))
    {U : Set Y} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ (W : Set Y) (hw : IsOpen W), W.Nonempty ∧ W ⊆ U ∧
      (M.restrictOpen hw).RegularInCharts (Ambient.model (count n B+1)) (fun x => code B (F x.val)) := by
  classical
  obtain ⟨x,hx⟩ := hn
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  let O := U ∩ {y | M.rep y j ≠ 0}
  have hO : IsOpen O := ho.inter (M.isOpen_chartDomain j)
  have hN : O.Nonempty := ⟨x,hx,hj⟩
  let e : Fin (count n B) ≃ (Fin n → Fin (B+1)) := (Fintype.equivFin _).symm
  have h (i : Fin (count n B)) := M.rational_of_test (f := fun y => moments B (F y) (e i)) hO hN
    (fun _ hy => hy.2) (hS.sumGraph B (term (e i))) (fun y hy z =>
      sumGraph_iff B _ z (F y) (he j y hy.2) (hB y))
  choose V p hv hn' _ hp using h
  have hd : Dense (⋂₀ range V) := (finite_range V).dense_sInter (by rintro _ ⟨i,rfl⟩; exact hv i)
    (by rintro _ ⟨i,rfl⟩; exact (hv i).dense (hn' i))
  rw [sInter_range] at hd
  let W := O ∩ ⋂ i,V i
  have hw : IsOpen W := hO.inter (isOpen_iInter_of_finite hv)
  refine ⟨W,hw,hd.inter_open_nonempty _ hO hN,fun _ hy => hy.1.1,?_⟩
  intro t
  refine ⟨univ,j,0,Fin.cons 1 (fun i => (p i).1),Fin.cons 1 (fun i => (p i).2),isOpen_univ,mem_univ t,fun y _ => ?_⟩
  have hc := Ambient.chart_embed (moments B (F y.val) ∘ e)
  refine ⟨y.property.1.2,hc.1,fun k => ?_⟩
  change _ ∧ (Ambient.model _).chart 0 (Ambient.embed (moments B (F y.val) ∘ e)) k = _
  rw [hc.2]
  cases k using Fin.cases with
  | zero => simp
  | succ i => exact hp i _ (mem_iInter.mp y.property.2 i)

end
end ZilberPink.AffineTest
