import ZilberPink.RealScaleChart
import ZilberPink.RealScaleRepresentative

/-!
# Countably many prescribed nonvanishings on the ordinary real locus of a residue prime
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

namespace Data
variable (D : Data)

open PrimeChart Coordinates MvPolynomial
variable {m : ℕ}

def prime (x : Fin m → D.R) : Spec m :=
  ⟨RingHom.ker (D.reduce.comp (D.ev x)),RingHom.ker_isPrime _⟩

variable {D} {x : Fin m → D.R}

private theorem star_eval (v : Vec m) (p : Pol m) :
    eval (star v) (p.map (starRingEnd ℂ)) = star (eval v p) := by
  rw [eval_map]
  exact (eval₂_comp (starRingEnd ℂ) v p).symm

theorem exists_real_avoiding (hr : ∀ i, Negligible D.L D.u D.g (fun n => (((x i).val n).im:ℂ)))
    {S : Set (Pol m)} (hs : S.Countable) (hn : ∀ p ∈ S, D.reduce (D.ev x p) ≠ 0) :
    ∃ v : Vec m, (∀ i, (v i).im = 0) ∧ (∀ p, D.reduce (D.ev x p) = 0 → eval v p = 0) ∧
      ∀ p ∈ S, eval v p ≠ 0 := by
  classical
  let P := D.prime x
  have ha (q : Pol m) (hq : q ∉ P.asIdeal) : ∃ v ∈ PrimeChart.locus P, v ∈ realSlice m ∧ eval v q ≠ 0 := by
    obtain ⟨v,hv,he,hh⟩ := exists_real_solution hr {q} (by
      intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact hq)
    exact ⟨v,he,hv,hh _ (Finset.mem_singleton_self _)⟩
  have hbar (p : Pol m) (hp : p ∈ P.asIdeal) : p.map (starRingEnd ℂ) ∈ P.asIdeal := by
    by_contra hb
    obtain ⟨v,hv,hv',ht⟩ := ha _ hb
    rw [←realSlice_iff.mp hv',star_eval,hv _ hp,star_zero] at ht
    exact ht rfl
  have hb : MapsTo star (PrimeChart.locus P) (PrimeChart.locus P) := by
    intro v hv p hp
    have hh := star_eval (star v) p
    rw [star_star,hv _ (hbar p hp)] at hh
    exact star_eq_zero.mp hh.symm
  obtain ⟨s,q,_,hq,hC⟩ := exists_chart_open P
  obtain ⟨v,hv,hv',he⟩ := ha q hq
  obtain ⟨C⟩ := hC v hv he
  obtain ⟨y,hy,hr,ht⟩ := chart_countable C hv hv' hb hs hn
  exact ⟨y,hr,hy,ht⟩
end Data
end
end ZilberPink.Precision.RealScale
