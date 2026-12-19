import ZilberPink.RamifiedReturns
import ZilberPink.LocalPacketConstants

/-!
# Low arithmetic data for a family of plane covers

Any fixed number field containing the Gaussian
field and any fixed choice of prime above a
positive rational integer are allowed.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter Coordinates Metric
open scoped Topology

structure Datum where
  E : CoeffField
  finite : NumberField E
  gaussian : Gaussian.field ≤ E
  P : Ideal (𝓞 E)
  prime : P.IsPrime
  k : ℕ
  pos : 0 < k
  mem : (k:𝓞 E) ∈ P

attribute [instance] Datum.finite

theorem exists_datum (E : CoeffField) [NumberField E] (h : Gaussian.field ≤ E) :
    ∃ t : Datum, t.E = E ∧ t.k = 2 := by
  obtain ⟨P,hP,hp⟩ := exists_prime E
  exact ⟨⟨E,inferInstance,h,P,hP,2,by decide,hp⟩,rfl,rfl⟩

def Datum.Bounded (T : Datum) (H : ℝ) : Prop :=
  (Module.finrank ℚ T.E:ℝ) ≤ H ∧ Generated T.E H ∧ (T.k:ℝ) ≤ Real.exp H

def Low (L : Filter ℕ) (u : ℕ → ℕ) (T : ℕ → Datum) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ a in L, (T a).Bounded (fineScale u δ a)

def Datum.Simultaneous (T : Datum) (z : ℂ) (H K : ℝ) : Prop :=
  ∃ (m : ℕ) (D : ℝ), 2 ≤ m ∧ Source T.P T.k m z D ∧
    (Module.finrank ℚ T.E:ℝ)*m*H ≤ K ∧ 0 ≤ H

theorem Datum.Simultaneous.packet {T : Datum} {z : ℂ} {H K : ℝ} (h : T.Simultaneous z H K)
    {F : Polynomial (Polynomial (𝓞 T.E))} {n : ℕ} (hp : Ramification T.P F n) :
    PacketBound T.E z H K (fiber (base T.E) F z) := by
  obtain ⟨m,_,hm,hs,hb,hH⟩ := h
  exact hp.packet hs T.prime T.mem hm T.pos T.gaussian hH hb

theorem Datum.Simultaneous.polynomial {T : Datum} {z : ℂ} {H K : ℝ} (h : T.Simultaneous z H K)
    {p : Polynomial (𝓞 T.E)} (hp : Ramified T.P p) :
    PacketBound T.E z H K (view (embed p)-C z) := by
  obtain ⟨m,_,hm,hs,hb,hH⟩ := h
  exact hs.packet T.gaussian T.prime T.mem hm hH hb hp

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {T : ℕ → Datum}

theorem Datum.low (T : Datum) (hu : Tendsto u (L : Filter ℕ) atTop) : Low L u (fun _ => T) := by
  intro δ hδ
  obtain ⟨H,hH⟩ := exists_generator_bound T.E
  have ht := tendsto_fineScale hu hδ
  filter_upwards [ht.eventually (eventually_ge_atTop (Module.finrank ℚ T.E:ℝ)),
    ht.eventually (eventually_ge_atTop H),ht.eventually (eventually_ge_atTop (T.k:ℝ))] with a h₁ h₂ h₃
  exact ⟨h₁,hH.mono h₂,by linarith [Real.add_one_le_exp (fineScale u δ a)]⟩

variable {m : ℕ} {g κ C : ℝ} {x : ℕ → Vec m}

theorem simultaneous_projection (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hd : m = 1) (i : Fin m) (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a i‖ ≤ C) (hT : Low L u T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (t : Vec m) (d h : ℕ),
      t ∈ ball (x a) (fineRadius u κ a) ∧ Locus.ArithmeticCost t d h ∧
        (d:ℝ)*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
        (T a).Simultaneous (t i) (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) := by
  subst m
  rw [Subsingleton.elim i 0] at hx
  obtain ⟨ε,δ,he,hδ,h⟩ := exists_plane_returns hu hm hi hk hx
  refine ⟨ε,he,?_⟩
  filter_upwards [h,hT _ hδ] with a ha hT
  let D := T a
  obtain ⟨z,d,b,H,hd,hs,ht,hc,h,_⟩ := ha D.E D.gaussian hT.1 hT.2.1 D.P D.prime D.k D.pos hT.2.2 D.mem
  refine ⟨fun _ => z,_,b,?_,hc,by simpa only [Nat.cast_mul] using h,⟨d,H,hd,hs,h,by positivity⟩⟩
  rw [mem_ball,dist_comm,dist_eq_norm]
  apply (pi_norm_lt_iff (Real.exp_pos _)).mpr
  intro j
  rw [Subsingleton.elim j 0]
  exact ht

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
