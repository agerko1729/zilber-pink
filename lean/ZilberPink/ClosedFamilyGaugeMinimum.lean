import ZilberPink.ClosedFamilyGauge

/-! Changing the splitting by a real isometry commuting with the deck action preserves the horizontal disks. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

open PathCover Arithmetic

variable {S : Set (Mat r)} {T : Mat r} {A : ModelObj} {z : A.X}
  {α : Type} {l : Filter α} {H : α → A.Universal z → Mat r}
  {c : A.Universal z → ℂ} {ρ : A.M.Loops z →* Square ℤ r}

def WeakMinimum (S : Set (Mat r)) (Q : Square ℚ r) (W : Mat r) : Prop :=
  ∀ T, Gauge S Q T → ‖W‖ ≤ ‖T.transpose * W * T‖ + 1

theorem exists_weakMinimum (S : Set (Mat r)) (Q : Square ℚ r) (w : ℤ) (a : Fin r → ℤ) (B : Mat r) :
    ∃ T, Gauge S Q T ∧ WeakMinimum S Q (weilForm w a Q (T * B)) := by
  let N := (fun T => ‖weilForm w a Q (T * B)‖) '' {T | Gauge S Q T}
  have hn : N.Nonempty := ⟨_,1,Gauge.one,rfl⟩
  have hb : BddBelow N := ⟨0,by rintro _ ⟨T,_,rfl⟩; exact norm_nonneg _⟩
  obtain ⟨_,⟨T,hT,rfl⟩,hh⟩ := exists_lt_of_csInf_lt hn (lt_add_one (sInf N))
  refine ⟨T,hT,fun U hU => ?_⟩
  rw [← hU.weil,←mul_assoc]
  exact hh.le.trans (add_le_add_left (csInf_le hb ⟨U⁻¹*T,hU.inv.mul hT,rfl⟩) 1)

theorem Gauge.equivariant {F : A.Universal z → Mat r} (ht : Gauge (Set.range (imageMatrix ρ)) Q T)
    (h : Equivariant Q ρ F) : Equivariant Q ρ (fun q => T * F q) := by
  intro g
  obtain ⟨e,he,hI,hQ,hf⟩ := h g
  refine ⟨e,he,hI,hQ,fun q => ?_⟩
  change e.l * (T * F (deck g q)) = T * F q
  rw [←mul_assoc,ht.commute _ ⟨g,he.symm⟩,mul_assoc,hf]

theorem HasDisk.gauge {q : A.Universal z} (h : HasDisk c l w a Q H q)
    {T : α → Mat r} (ht : ∀ i, Gauge S Q (T i)) : HasDisk c l w a Q (fun i p => T i * H i p) q := by
  obtain ⟨U,b,ho,hx,hb,hf⟩ := h
  exact ⟨U,b,ho,hx,hb,hf.mono fun i hi z hz => (ht i).horizontal (hi z hz)⟩

theorem Compare.bounded {p q : A.Universal z} (h : Compare l w a Q H p q)
    (hb : Bounded l w a Q (fun i => H i q)) : Bounded l w a Q (fun i => H i p) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,hb⟩ := hb
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [h,hb] with i hi hb j
  have ht := hi (Pi.single j 1) (by simp)
  simp [DiskMetric.sq,MetricCompact.quadratic] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hb j) hC)

theorem bound_deck (hc : Continuous c) (hh : ∀ q, HasDisk c l w a Q H q)
    (he : ∀ᶠ i in l, Equivariant Q ρ (H i)) (q : A.Universal z) :
    ∀ M ∈ Set.range (imageMatrix ρ), Bound l w a Q (fun i => H i q) M := by
  have hp := (hh q).polarized
  rintro _ ⟨g,rfl⟩
  obtain ⟨C,hC,h⟩ := compare_global hc hh (deck g q) q
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he,hp,(hh (deck g q)).polarized] with i hi he hp hp' v hv
  obtain ⟨e,he,hI,hQ,hg⟩ := he g
  have hm : e ∈ integralFlagTransports a Q Q (H i (deck g q)) (H i q) := by
    refine ⟨hI,hQ,fun p => ?_⟩
    unfold step
    rw [← columnSpace_mul,hg]
  rw [←he]
  exact (quadratic_weilForm_transport hp' hp hm v).le.trans (hi v hv)

end
end ZilberPink.Coordinates.ClosedFamily
