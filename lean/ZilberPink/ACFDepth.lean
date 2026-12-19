import ZilberPink.ACFBands

/-!
# The last stable depth of an integral summand

The last stable depth is the smallest valuation
of a nonzero transverse entry of any group element
in an adapted frame.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

variable {Γ : Type} [Group Γ] {q : ℕ} (A : Action Γ (Space q)) (F : Frame q) (J : Finset (Fin q))

def transverse (g : Γ) (i j : Fin q) : R := F.eval i (A.ρ g (column (F.vec j)))

theorem mem_thick {m : ℕ} {x : Space q} :
    x ∈ thick (F.space J) m ↔ ∀ i ∉ J, (2:R)^m ∣ F.eval i x := by
  constructor
  · rintro hv i hi
    obtain ⟨y,hy,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    change (2:R)^m ∣ F.eval i (y + (2:R)^m • z)
    rw [map_add,F.mem_space.mp hy i hi,zero_add,map_smul,smul_eq_mul]
    exact dvd_mul_right _ _
  intro hx
  rw [← F.expand x]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ J
  · exact Submodule.mem_sup_left ((F.space J).smul_mem _ (F.vec_mem hi))
  obtain ⟨b,hb⟩ := hx i hi
  rw [hb,mul_smul]
  exact Submodule.mem_sup_right ⟨b • column (F.vec i),rfl⟩

theorem stable_thick_iff (m : ℕ) : A.Stable (thick (F.space J) m) ↔
    ∀ g, ∀ i ∉ J, ∀ j ∈ J, (2:R)^m ∣ transverse A F g i j := by
  constructor
  · intro h g i hi j hj
    exact (mem_thick F J).mp (h g _ (Submodule.mem_sup_left (F.vec_mem hj))) i hi
  intro h g
  change thick (F.space J) m ≤ (thick (F.space J) m).comap (A.ρ g).toLinearMap
  refine sup_le (Submodule.span_le.mpr ?_) (fun _ hx => Submodule.mem_sup_right (map_multiples _ hx))
  rintro _ ⟨j,hj,rfl⟩
  exact (mem_thick F J).mpr fun i hi => h g i hi j hj

structure LastDepth (l : ℕ) : Prop where
  stable : A.Stable (thick (F.space J) l)
  entry : ∃ g, ∃ i ∉ J, ∃ j ∈ J, transverse A F g i j ≠ 0 ∧ (transverse A F g i j).valuation = l

theorem exists_lastDepth (hn : ¬ A.Stable (F.space J)) : ∃ l, LastDepth A F J l := by
  classical
  let P (l : ℕ) := ∃ g, ∃ i ∉ J, ∃ j ∈ J, transverse A F g i j ≠ 0 ∧ (transverse A F g i j).valuation = l
  have he : ∃ l, P l := by
    by_contra he
    apply hn
    intro g
    change F.space J ≤ (F.space J).comap (A.ρ g).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    refine F.mem_space.mpr fun i hi => ?_
    by_contra hc
    exact he ⟨_,g,i,hi,j,hj,hc,rfl⟩
  let l := Nat.find he
  refine ⟨l,(stable_thick_iff _ _ _ _).mpr ?_,Nat.find_spec he⟩
  intro g i hi j hj
  let a := transverse A F g i j
  change (2:R)^l ∣ a
  by_cases ha : a = 0
  · exact ha.symm ▸ dvd_zero _
  have hl : l ≤ a.valuation := Nat.find_min' he ⟨g,i,hi,j,hj,ha,rfl⟩
  exact (pow_dvd_pow _ hl).trans ((digit_dvd a ha _).mpr dvd_rfl)

variable {A F J} {l : ℕ}

theorem LastDepth.stable_iff (h : LastDepth A F J l) (m : ℕ) : A.Stable (thick (F.space J) m) ↔ m ≤ l := by
  rw [stable_thick_iff]
  constructor
  · intro hs
    obtain ⟨g,i,hi,j,hj,hn,hl⟩ := h.entry
    have hc : transverse A F g i j ∣ (2:R)^l := by rw [← hl]; exact (digit_dvd _ hn _).mp dvd_rfl
    have he : (2:R)^m ∣ (↑((2:ℤ)^l):R) := by
      rw [Int.cast_pow,Int.cast_ofNat]
      exact (hs g i hi j hj).trans hc
    have hd := (PadicInt.pow_p_dvd_int_iff _ _).mp he
    have hh : 2^m ∣ (2:ℕ)^l := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (pow_pos (by decide) l) hh)
  intro hm g i hi j hj
  exact (pow_dvd_pow _ hm).trans ((stable_thick_iff A F J l).mp h.stable g i hi j hj)

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
