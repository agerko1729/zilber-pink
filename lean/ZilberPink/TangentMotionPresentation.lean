import ZilberPink.TangentMotionBare

/-!
# Recovering the tangent test for an equation with a polynomial adapted frame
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

theorem omissions_iff_solvable_of_adapted {W : Space d P.card} (hx : IsAlgebraic ℚ x.val)
    (R : Realization V (fun t => system d P.card (W,t))) (hs : scalarPart W = polePolynomial P)
    (hn : NormalSplit P (fun t => system d P.card (W,t)) d)
    {B : PolMat r} (hB : ∀ t, (evaluate B t).det ≠ 0) (hf : FlatForm.Adapted R (evaluate B)) :
    OmitsDisks V x ↔ SolvableTangents P W := by
  obtain ⟨e,Q,hq,h⟩ := exists_filtered_data R hn hB hf
  let y : Vec 0 := 0
  obtain ⟨b,hQ,hB⟩ := common_bound Q B
  obtain ⟨L,hL,hI⟩ := exists_free_mark (allData W (numbered P) b Q B y) r
  obtain ⟨n,D,hD⟩ := Specialization.exists_regular_chart (pack (allData W (numbered P) b Q B y) L)
  let J := R.C (AffineLine.of x.val x.property) x.val
  have hJ : J.det ≠ 0 := R.det (AffineLine.of x.val x.property)
  let N := J⁻¹ * L
  have he : J * N = L := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hJ)
  have hN : N.det ≠ 0 := fun hh => hL (by rw [← he,det_mul,hh,mul_zero])
  have hret (γ : Path x x) : returnMatrix (fun t => system d P.card (W,t)) γ L =
      N⁻¹ * V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ)) * N := by
    rw [← he,returnMatrix_mul (fun s => R.analytic_connection (γ s).property) _ _ hN,R.returnMatrix_eq_betti]
  have hg : L.transpose * overPoles P e Q x.val * L = N.transpose * FlatForm.Q V (AffineLine.of x.val x.property) * N := by
    rw [← he,← hq.eq x.property,← FlatForm.recovered R x.property,transpose_mul]
    simp only [mul_assoc,J]
  obtain ⟨S,hS,hG,ht⟩ := packet_leaves D hD hI hQ hB hL hs hn h hx
  letI := hS
  let O := primary d P.card b 0
  let T := universalB d P.card b 0
  let U := universalQ d P.card b 0
  let v := polesOf d P.card b 0
  obtain ⟨hp,hA,hk,hF,hL',hQ'⟩ := unpack_family (R := R) (x := x) D hQ hB he hN
  have hh : HodgeChart D O U T v e V x N S :=
    hodgeChart_of_central (R := R) (L := L) (Z := Q) (T := B) (N := N) (x := x) (S := S) (e := e) (C := D) (W := O) (Q := U) (B := T) (v := v)
      hD hN hI (fun i => slot_regular D (.inr (.inl i))) hp hA hk hF hf hL' hQ' hret hg hG ht
  let s := fun i : Fin P.card => Fintype.equivFin (Packet d P.card (count r b 0)) (.inr (.inl i))
  let π := fun i : Slots d P.card => Fintype.equivFin (Packet d P.card (count r b 0)) (.inl i)
  have hO : basis O = fun y => y ∘ π := basis_primary _ _ _ _
  rw [hh.omissions_iff_operator s rfl π hO hx]
  apply solvableTangents_congr
  have ha : active D (basis O) 0 = setMark W L := by
    rw [show O = primary _ _ _ _ from rfl,basis_primary]
    exact active_center D
  funext j
  have hw := congrFun ha (slot d P.card j)
  change basis O (source D 0) (slot d P.card j) = W (slot d P.card j)
  unfold slot
  unfold slot at hw
  generalize (Fintype.equivFin (BareIndex d P.card)).symm j = i at hw ⊢
  cases i <;> exact hw

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
