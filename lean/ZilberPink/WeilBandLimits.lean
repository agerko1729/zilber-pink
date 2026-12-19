import ZilberPink.ACWUpper

/-! # Convergence of rescaled operators and their commutators -/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix SplitLimit
open scoped Topology

noncomputable section

variable {r : ℕ}

abbrev Family (r : ℕ) := ℕ → Mat r

def Limit {E : Type*} [TopologicalSpace E] (f : ℕ → E) := ∃ x, Tendsto f atTop (𝓝 x)

theorem limit_const {E : Type*} [TopologicalSpace E] (x : E) : Limit (fun _ => x) := ⟨x,tendsto_const_nhds⟩

theorem Limit.congr {E : Type*} [TopologicalSpace E] {f g : ℕ → E} (h : Limit f) (he : f =ᶠ[atTop] g) : Limit g := by
  obtain ⟨x,h⟩ := h
  exact ⟨x,h.congr' he⟩

variable {A B : Family r} {s : ℕ → ℂ}

theorem Limit.add (h : Limit A) (g : Limit B) : Limit (A+B) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,g⟩ := g
  exact ⟨x+y,h.add g⟩

theorem Limit.sub (h : Limit A) (g : Limit B) : Limit (A-B) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,g⟩ := g
  exact ⟨x-y,h.sub g⟩

theorem Limit.mul (h : Limit A) (g : Limit B) : Limit (A*B) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,g⟩ := g
  exact ⟨x*y,h.mul g⟩

theorem Limit.scale (hs : Limit s) (h : Limit A) : Limit (fun n => s n • A n) := by
  obtain ⟨c,hs⟩ := hs
  obtain ⟨x,h⟩ := h
  exact ⟨c • x,hs.smul h⟩

def ad (N : Mat r) (A : Family r) : Family r := fun n => SplitLimit.comm N (A n)

variable (N X : Mat r) (A B : Family r)

theorem ad_add : ad N (A+B) = ad N A + ad N B := by funext n; simp only [ad,SplitLimit.comm,Pi.add_apply,add_mul,mul_add];abel

theorem ad_sub : ad N (A-B) = ad N A - ad N B := by funext n; simp only [ad,SplitLimit.comm,Pi.sub_apply,sub_mul,mul_sub];abel

theorem ad_mul : ad N (A*B) = ad N A * B + A * ad N B := by
  funext n
  simp only [ad,SplitLimit.comm,Pi.add_apply,Pi.mul_apply,sub_mul,mul_sub,mul_assoc]
  abel

theorem ad_scale (c : ℕ → ℂ) : ad N (fun n => c n • A n) = fun n => c n • ad N A n := by
  funext n
  simp [ad,SplitLimit.comm,smul_sub]

theorem ad_comm : ad N (ad X A) = ad X (ad N A) + ad (SplitLimit.comm N X) A := by
  funext n
  simp only [ad,SplitLimit.comm,Pi.add_apply,sub_mul,mul_sub,mul_assoc]
  abel

theorem ad_const_smul (c : ℂ) : ad (c • N) A = c • ad N A := by
  funext n
  simp [ad,SplitLimit.comm,smul_sub]

theorem ad_const_add : ad (N+X) A = ad N A + ad X A := by
  funext n
  simp only [ad,SplitLimit.comm,Pi.add_apply,add_mul,mul_add]
  abel

end
end ZilberPink.Coordinates.WeilBand
