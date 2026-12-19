import ZilberPink.CycloCover
import ZilberPink.ConductorCost
import ZilberPink.ConductorSet
import ZilberPink.ClusterReturns

/-!
# Strict simultaneous packets for arbitrary monic irreducible curve equations

The saving and the permitted growth exponent
for the field degree are uniform. At each
index any finite set of monic irreducible
equations over that field is allowed.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter Coordinates
open scoped Topology
open CycloSpecialization (atValue join specialize pencil equation branchTest)

variable {E : CoeffField} {m N : ℕ} {t : ℂ} {r D : ℝ}

theorem ConjugateSet.atValue {S : Finset ℂ} (h : ConjugateSet E m N S) {z : ℂ} (hz : z ∈ S)
    {F : Polynomial (Polynomial E)} (hm : F.Monic) (ht : Transitive E z (atValue F z))
    {H K : ℝ} (hH : 0 ≤ H) (hK : (Module.finrank ℚ E:ℝ)*m*H ≤ K) :
    Packets E z S H K (atValue F) := by
  refine h.packets hz (CycloSpecialization.map_value F z) ?_ (hm.map _) ht hH hK
  intro J _ hJ hz
  have he : join E z ≤ J := sup_le hJ (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz))
  let q := (specialize F z).map (IntermediateField.inclusion he).toRingHom
  refine ⟨q,?_⟩
  unfold view q
  rw [Polynomial.map_map]
  exact CycloSpecialization.view_specialize _ _

theorem Data.simultaneous [NumberField E] (h : Data m t r (Real.exp D)) (hD : 0 < D)
    (hg : Gaussian.field ≤ E) (U : Finset (Polynomial (Polynomial E)))
    (hU : ∀ F ∈ U, CycloSpecialization.Cover F) (B : ℕ) :
    ∃ (n : ℕ) (S : Finset ℂ), B ≤ n ∧ ConjugateSet E (m+2) n S ∧ ∀ x ∈ S, ‖x-t‖ < r ∧
      (∃ b : ℕ, Locus.ArithmeticCost (fun _ : Fin 1 => x) (Module.finrank ℚ E*(m+2)*n) b ∧
        ((m+2:ℕ):ℝ)*(1+b) ≤ 2*((m+2:ℕ)+17*D)) ∧
      ∀ F ∈ U, (atValue F x).Separable ∧ Transitive E x (atValue F x) := by
  classical
  let H := U.sup (fun F => (branchTest F).natDegree)
  obtain ⟨N,⟨P⟩,hN,hB⟩ := ((h.exists_pencil hg).and
    ((eventually_gt_atTop H).and (eventually_ge_atTop B))).exists
  have hd (F : Polynomial (Polynomial E)) (hF : F ∈ U) : (branchTest F).natDegree < P.num.natDegree := by
    rw [P.num_degree]
    exact ((Finset.le_sup (f:=fun F => (branchTest F).natDegree) hF).trans_lt hN).trans_le
      (Nat.le_mul_of_pos_left N (by omega))
  have hq : P.num.Monic := P.monic.map _
  obtain ⟨a,ha⟩ := eventually_atTop.mp (CycloSpecialization.simultaneous hq P.den_degree P.den_nonzero P.irreducible U hU hd)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes a
  have hζ := Complex.isPrimitiveRoot_exp_of_coprime 1 p hp'.ne_zero (by simp)
  have hs := ha p hp hp'
  obtain ⟨n,S,hn,hS,hs'⟩ := P.cluster hp' (fun ζ hζ => (hs ζ hζ).1) h.1 (Real.exp_pos _) hζ
  refine ⟨n,S,hB.trans hn,hS,fun x hx => ?_⟩
  obtain ⟨hx,ξ,hξ,he,hd⟩ := hs' x hx
  obtain ⟨b,⟨J,hJ,hg',hx',hdeg,hc⟩,hb⟩ := P.cost hg hD hp' hξ (hs ξ hξ).1 he
  exact ⟨hx,⟨b,⟨J,hJ,hg',hx',hdeg.trans hd,hc⟩,hb⟩,(hs ξ hξ).2 x he⟩

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_cyclotomic_returns (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∃ m : ℕ,
      ∀ (E : CoeffField) [NumberField E], Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ∀ (U : Finset (Polynomial (Polynomial E))), (∀ F ∈ U, CycloSpecialization.Cover F) → ∀ B : ℕ,
          ∃ (N : ℕ) (S : Finset ℂ), B ≤ N ∧ ConjugateSet E m N S ∧ ∀ z ∈ S, ‖z-x a 0‖ < fineRadius u κ a ∧
            ∃ h : ℕ, Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ E*m*N) h ∧
              (Module.finrank ℚ E:ℝ)*m*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
              ∀ F ∈ U, (atValue F z).Separable ∧ Transitive E z (atValue F z) ∧
                Packets E z S (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) (atValue F) := by
  obtain ⟨ε,δ,hε,hδ,h⟩ := uniform_data hu hm hi hk hx
  refine ⟨ε,δ,hε,hδ,?_⟩
  filter_upwards [h] with a h
  obtain ⟨m,D,hD,hdata,hb⟩ := h
  refine ⟨m+2,fun E hE hg hE' U hU B => ?_⟩
  obtain ⟨N,S,hN,hS,h⟩ := hdata.simultaneous hD hg U hU B
  refine ⟨N,S,hN,hS,fun z hz => ?_⟩
  obtain ⟨hr,⟨b,hcost,hH⟩,htrans⟩ := h z hz
  have hK := hb E b hE' hH
  refine ⟨hr,b,hcost,hK,fun F hF => ?_⟩
  obtain ⟨hs,ht⟩ := htrans F hF
  exact ⟨hs,ht,hS.atValue hz (hU F hF).monic ht (by positivity) hK⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
