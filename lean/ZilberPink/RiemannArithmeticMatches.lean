import ZilberPink.RiemannArithmeticNatural
import ZilberPink.RiemannArithmeticRealize

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

def baseAut (z : punctured P) : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | σ z.val = z.val ∧ ∀ x, x ∈ P ↔ σ x ∈ P}
  one_mem' := ⟨rfl,fun _ => Iff.rfl⟩
  mul_mem' {σ τ} hs ht := ⟨(congrArg σ ht.1).trans hs.1,fun a => (ht.2 a).trans (hs.2 _)⟩
  inv_mem' {σ} hs := by
    refine ⟨σ.injective ((σ.apply_symm_apply _).trans hs.1.symm),fun x => ?_⟩
    change x ∈ P ↔ σ.symm x ∈ P
    simpa only [σ.apply_symm_apply] using (hs.2 (σ.symm x)).symm

abbrev Enough (P : Finset ℂ) := Presentations P (fun M => M.HasConjugates)

namespace Substitution

variable {z : punctured P} (σ : baseAut z)

structure Test where
  n : ℕ
  M : Model P n
  N : Model P n
  conjugate : M.Conjugate σ.val N
  point : M.layer z

def Matches (a b : Completed z) : Prop :=
  ∀ (n : ℕ) (M N : Model P n) (h : M.Conjugate σ.val N) (x : M.layer z),
    h.lift σ.property.1 (M.turn z a x) = N.turn z b (h.lift σ.property.1 x)

variable {σ} (hP : Enough P) {a b c : Completed z}

theorem Matches.symm (h : Matches σ a b) : Matches σ⁻¹ b a := by
  intro n M N k x
  have hh := h n N M k.symm (k.lift (σ⁻¹).property.1 x)
  apply k.symm.lift_injective σ.property.1
  have he (x : M.layer z) : k.symm.lift σ.property.1 (k.lift (σ⁻¹).property.1 x) = x :=
    Subtype.ext (k.symm_map _)
  exact (he _).trans ((congrArg (M.turn z b) (he x).symm).trans hh.symm)

theorem Matches.ident (a : Completed z) : Matches 1 a a := by
  intro n M N h x
  let H : Arrow M M := ⟨id,continuous_id,fun _ => rfl⟩
  let J := H.conjugate (Model.Conjugate.ident M) h
  have he (y : M.layer z) : J.layer y = h.lift (show (1 : baseAut z).val z.val = _ from rfl) y := by
    apply Subtype.ext
    have hh := H.conjugate_map (Model.Conjugate.ident M) h y.val
    rw [Model.Conjugate.map_ident] at hh
    exact hh
  simpa only [he] using J.natural a x

theorem Matches.one (σ : baseAut z) : Matches σ 1 1 := by
  intro n M N h x
  simp

theorem Matches.mul {a' b' : Completed z} (h : Matches σ a b) (k : Matches σ a' b') :
    Matches σ (a*a') (b*b') := by
  intro n M N e x
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,h n M N e,k n M N e]

theorem Matches.unique (hP : Enough P) (h : Matches σ a b) (k : Matches σ a c) : b = c := by
  refine hP.separates z fun n M hM x => ?_
  obtain ⟨N,e⟩ := hM (σ⁻¹).val (σ⁻¹).property.2
  exact e.lift_injective (σ⁻¹).property.1 ((h.symm n M N e x).trans (k.symm n M N e x).symm)

theorem Matches.comp_unique (hP : Enough P) {τ : baseAut z} {v : Completed z}
    (h : Matches σ a b) (k : Matches τ b c) (l : Matches (τ*σ) a v) : c = v := by
  refine hP.separates z fun n M hM x => ?_
  obtain ⟨N,e⟩ := hM (τ⁻¹).val (τ⁻¹).property.2
  obtain ⟨K,d⟩ := hM ((τ*σ)⁻¹).val ((τ*σ)⁻¹).property.2
  have hj : N.Conjugate (σ⁻¹).val K := by
    have ht : (τ⁻¹).val.symm.trans ((τ*σ)⁻¹).val = (σ⁻¹).val := by
      change (τ.val*σ.val)⁻¹ * (τ.val⁻¹)⁻¹ = σ.val⁻¹
      simp
    rw [← ht]
    exact e.symm.trans d
  have he (y : M.layer z) : d.lift ((τ*σ)⁻¹).property.1 y =
      hj.lift (σ⁻¹).property.1 (e.lift (τ⁻¹).property.1 y) := by
    apply Subtype.ext
    apply K.F.pos_inj
    change K.F.pos (d.map y.val) = K.F.pos (hj.map (e.map y.val))
    rw [d.pos,hj.pos,e.pos]
    rfl
  apply d.lift_injective ((τ*σ)⁻¹).property.1
  rw [l.symm n M K d,he,he,k.symm n M N e,h.symm n N K hj]

end Substitution

end
end ZilberPink.RiemannCover
