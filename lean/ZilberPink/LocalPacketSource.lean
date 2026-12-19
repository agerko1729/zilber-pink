import ZilberPink.LocalPacketFinite
import ZilberPink.LocalPacketMass

/-!
# Cost and simultaneous conjugates for an Eisenstein source
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {E : CoeffField} [NumberField E] {P : Ideal (𝓞 E)} {k m : ℕ} {H : ℝ} {z : ℂ}
    (h : Source P k m z H) (hG : Gaussian.field ≤ E) (hP : P.IsPrime)
    (hk : (k:𝓞 E) ∈ P) (hm : 2 ≤ m)
include h

theorem Source.field :
    ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ z ∈ J ∧ Module.finrank ℚ J ≤ Module.finrank ℚ E * m := by
  obtain ⟨c,q,_,_,hq,_,hz⟩ := h
  let f := embed (perturb m c k q)
  have hf : f.Monic := (perturb_monic hq).map _
  have hd : f.natDegree = m := ((perturb_monic hq).natDegree_map _).trans (perturb_degree hq)
  obtain ⟨J,hJ,hi,hz',hr⟩ := Energy.Characters.Equation.field_of_root hf (by rw [← eval_map]; exact hz)
  exact ⟨J,hJ,hi,hz',hd ▸ hr⟩

include hG hP hk hm

theorem Source.cost (hH : 0 ≤ H) :
    ∃ n : ℕ, Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ E*m) n ∧
      (m:ℝ)*(1+n) ≤ 2*(m+H) := by
  obtain ⟨c,q,hc,hc',hq,hB,hz⟩ := h
  let f := perturb m c k q
  have hi : Irreducible (embed f) := by
    simpa [embed,f] using perturb_irreducible hq hP hm hc hc' hk (ramified_pow P (n:=1) zero_lt_one)
  have hd : f.natDegree = m := perturb_degree hq
  have ht := arithmeticCost_root hG (perturb_monic hq) hi (by rw [hd]; omega) hH hB hz
  rwa [hd] at ht

theorem Source.packet {A B : ℝ} (hA : 0 ≤ A) (hB : (Module.finrank ℚ E:ℝ)*m*A ≤ B)
    {p : Polynomial (𝓞 E)} (hp : Ramified P p) : PacketBound E z A B (view (embed p) - C z) := by
  obtain ⟨J,hJ,he,hz,hd⟩ := h.field
  letI := hJ
  let τ := (IntermediateField.inclusion he).toRingHom
  let u := (embed p).map τ
  let y : J := ⟨z,hz⟩
  let v := u - C y
  have hv : view v = view (embed p) - C z := by
    unfold view v u
    rw [Polynomial.map_sub,Polynomial.map_map,Polynomial.map_C]
    rfl
  have hu : u.Monic := (hp.1.map _).map τ
  have hd' : u.natDegree = p.natDegree := ((hp.1.map _).natDegree_map τ).trans (hp.1.natDegree_map _)
  have hlt : (C y).natDegree < u.natDegree := by rw [natDegree_C,hd']; exact hp.2.1
  have hmon : v.Monic := hu.sub_of_left (degree_lt_degree hlt)
  have hdeg : 0 < (view v).natDegree := by
    rw [view,hmon.natDegree_map,show v = u-C y from rfl,natDegree_sub_eq_left_of_natDegree_lt hlt,hd']
    exact hp.2.1
  obtain ⟨c,q,hc,hc',hq,_,hz'⟩ := h
  have hi : Irreducible ((embed (perturb m c k q)).comp (embed p)) := by
    simpa only [map_comp] using perturb_irreducible hq hP hm hc hc' hk hp
  have hs : (view v).Separable := by rw [hv]; exact separable_lifts hi hz'
  have ht : Transitive E z (view v) := by
    intro a b ha hb
    rw [hv,eval_sub,eval_C,sub_eq_zero] at ha hb
    exact cover_fiber hi hz' ha hb
  have hB' : (Module.finrank ℚ J:ℝ)*A ≤ B :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hA).trans hB
  rw [← hv]
  exact packetBound_of_transitive (hG (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
    he hz hmon hdeg hs ht hA hB'

end
end ZilberPink.Precision.LineApprox.LocalPacket
