import ZilberPink.ConstantPacketOrbit

/-!
# Packet bounds with additional fixed constants

The selected embeddings fix the extra field
pointwise, even in further arbitrary extensions.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation

def constantPacket (B F : CoeffField) (z x y : ℂ) : Set (F →+* ℂ) :=
  {σ ∈ packets F z x y | ∀ a : F, (a:ℂ) ∈ B → σ a = a}

def SimultaneousOver (B : CoeffField) (z : ℂ) (H K : ℝ) : Prop :=
  ∀ p : Polynomial ℤ, ramified p → p.natDegree.Coprime (fixedAut B).index →
    ∃ S : Finset ℂ, S.Nonempty ∧ S.card = p.natDegree ∧ (∀ y, y ∈ S ↔ (poly p).eval y = z) ∧
    ∀ x ∈ S, ∃ (E : CoeffField) (_ : NumberField E), B ≤ E ∧ Complex.I ∈ E ∧ z ∈ E ∧ x ∈ E ∧
      ∀ (F : CoeffField) [NumberField F], E ≤ F → ∀ y ∈ S,
        0 < mass (constantPacket B F z x y) ∧ H ≤ p.natDegree * K * mass (constantPacket B F z x y)

theorem transport_mass {B E F : CoeffField} [NumberField E] [NumberField F]
    {z x y : ℂ} (hi : Complex.I ∈ E) (hz : z ∈ E) (hx : x ∈ E) (h : E ≤ F) (hb : B ≤ E)
    {τ : ℂ ≃+* ℂ} (h₀ : τ Complex.I = Complex.I) (h₁ : τ z = z) (h₂ : τ x = y)
    (h₃ : ∀ a : B, τ (a:ℂ) = a) : 1 ≤ Module.finrank ℚ E * mass (constantPacket B F z x y) := by
  apply one_le_mass h (τ.toRingHom.comp (algebraMap E ℂ))
  intro σ he
  have H (a : F) (n : ℂ) (hn : n ∈ E) (ha : (a:ℂ) = n) : σ a = τ n := by
    let v : E := ⟨n,hn⟩
    rw [show a = IntermediateField.inclusion h v from Subtype.ext ha]
    exact DFunLike.congr_fun he v
  refine ⟨fun a => ⟨fun ha => (H a _ hi ha).trans h₀,fun ha => (H a _ hz ha).trans h₁,
    fun ha => (H a _ hx ha).trans h₂⟩,?_⟩
  exact fun a ha => (H a _ (hb ha) rfl).trans (h₃ ⟨_,ha⟩)

theorem simultaneousOver_of_perturbed {m : ℕ} {q : Polynomial ℤ} (hq : q.natDegree < m)
    (hc : (perturbed m q).eval 0 < 0) {z : ℂ} (hz : (poly (perturbed m q)).eval z = 0)
    (B : CoeffField) [NumberField B] (hm : m.Coprime (fixedAut B).index)
    {d h : ℕ} (hcost : Locus.ArithmeticCost (fun _ : Fin 1 => z) d h)
    {H K : ℝ} (hH : 0 ≤ H) (hK : (Module.finrank ℚ B:ℝ)*d*H ≤ K) : SimultaneousOver B z H K := by
  obtain ⟨J,hJ,hg,hj,hd,_⟩ := hcost
  letI := hJ
  let T := B ⊔ J
  haveI : NumberField T := NumberField.of_module_finite ℚ T
  have hJT : J ≤ T := le_sup_right
  have hBT : B ≤ T := le_sup_left
  have hT : Module.finrank ℚ T ≤ Module.finrank ℚ B * d :=
    (IntermediateField.finrank_sup_le B J).trans (Nat.mul_le_mul_left _ hd)
  intro p hp hd'
  obtain ⟨S,hS,he⟩ := exists_lifts hq hp hz
  refine ⟨S,Finset.card_pos.mp (hS.symm ▸ hp.2.1),hS,he,?_⟩
  intro x hx
  obtain ⟨E,hE,hi,hx',hr⟩ := field_of_lift hp T (hJT (hj 0)) ((he x).mp hx)
  letI := hE
  have hI : Complex.I ∈ E := hi (hJT (hg (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))))
  have hz' : z ∈ E := hi (hJT (hj 0))
  have hb := hBT.trans hi
  refine ⟨E,hE,hb,hI,hz',hx',?_⟩
  intro F hF hef y hy
  obtain ⟨τ,h₀,h₃,h₁,h₂⟩ := cover_fiber_constants hq hc hp hm hd' hz ((he x).mp hx) ((he y).mp hy)
  have hh := transport_mass hI hz' hx' hef hb h₀ h₁ h₂ h₃
  let M := mass (constantPacket B F z x y)
  change 1 ≤ Module.finrank ℚ E * M at hh
  have hm : 0 < M := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ E)) hn]
  have ha : (Module.finrank ℚ E:ℝ) ≤ (Module.finrank ℚ B:ℝ)*d*p.natDegree := by
    exact_mod_cast hr.trans (Nat.mul_le_mul_right _ hT)
  have hc := hh.trans (mul_le_mul_of_nonneg_right ha hm.le)
  refine ⟨hm,?_⟩
  calc
    _ ≤ H*((Module.finrank ℚ B:ℝ)*d*p.natDegree*M) := le_mul_of_one_le_right hH hc
    _ = (p.natDegree:ℝ)*((Module.finrank ℚ B:ℝ)*d*H)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)) hm.le

end
end ZilberPink.Precision.LineApprox
