import ZilberPink.AASNearby

/-!
# The ring of moderate sequences and the prime ideal of negligible ones
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

structure Data where
  L : Ultrafilter ℕ
  u : ℕ → ℕ
  g : ℝ
  good : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop

namespace Data
variable (D : Data)

def ring : Subring (ℕ → ℂ) where
  carrier := {v | Moderate D.L D.u D.g v}
  zero_mem' := moderate_zero _ _ _
  one_mem' := moderate_one _ _ _
  add_mem' := fun hx hy => hx.add D.good hy
  mul_mem' := fun hx hy => hx.mul D.good hy
  neg_mem' := fun hx => hx.neg

abbrev R := ↥D.ring

def ideal : Ideal D.R where
  carrier := {v | Negligible D.L D.u D.g v.val}
  zero_mem' := negligible_zero _ _ _
  add_mem' := fun hx hy => hx.add D.good hy
  smul_mem' := fun p _ h => Moderate.mul_negligible D.good p.property h

instance : D.ideal.IsPrime where
  ne_top' := by
    intro h
    have ht : (1 : D.R) ∈ D.ideal := by rw [h];trivial
    have hn : Negligible D.L D.u D.g (fun _ => (1:ℂ)) := ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hn.tendsto_zero D.good))
  mem_or_mem' := by
    intro a b h
    by_cases ha : a ∈ D.ideal
    · exact Or.inl ha
    right
    obtain ⟨ht,hm⟩ := inv_of_not_negligible (show ¬Negligible D.L D.u D.g a.val from ha)
    have hn : Negligible D.L D.u D.g (fun n => a.val n * b.val n) := h
    exact (hm.mul_negligible D.good hn).congr (ht.mono fun _ he => inv_mul_cancel_left₀ he _)

abbrev K := D.R ⧸ D.ideal

def reduce : D.R →+* D.K := Ideal.Quotient.mk _

def coord (n : ℕ) : D.R →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℕ => ℂ) n).comp D.ring.subtype

def const : ℂ →+* D.R where
  toFun c := ⟨fun _ => c,moderate_const D.good c⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl

def emb : ℂ →+* D.K := D.reduce.comp D.const

instance : CharZero D.K := ⟨fun i j h => Nat.cast_injective (R:=ℂ)
  (D.emb.injective (by rwa [map_natCast,map_natCast]))⟩

theorem reduce_zero (x : D.R) : D.reduce x = 0 ↔ Negligible D.L D.u D.g x.val :=
  Ideal.Quotient.eq_zero_iff_mem

theorem reduce_eq (x y : D.R) : D.reduce x = D.reduce y ↔ Negligible D.L D.u D.g (fun n => x.val n - y.val n) := by
  rw [← sub_eq_zero,← map_sub,D.reduce_zero]
  rfl

theorem coord_ne {x : D.R} (h : D.reduce x ≠ 0) : ∀ᶠ n in (D.L : Filter ℕ), D.coord n x ≠ 0 :=
  (inv_of_not_negligible (mt (D.reduce_zero x).mpr h)).1

theorem reduce_of_zero {x : D.R} (h : ∀ᶠ n in (D.L : Filter ℕ), D.coord n x = 0) : D.reduce x = 0 :=
  (D.reduce_zero x).mpr ((negligible_zero _ _ _).congr (h.mono fun _ he => he.symm))
end Data
end
end ZilberPink.Precision.RealScale
