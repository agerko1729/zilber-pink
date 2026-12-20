import ZilberPink.BKUFieldLiftCons

/-!
# Projections are open on arithmetic orbits

For a sufficiently close conjugate of the projected tuple, an
automorphism realizing that conjugate can keep the entire tuple
in any prescribed neighborhood.
-/

namespace ZilberPink.Specialization

open Function Set Filter Coordinates
open scoped Topology
noncomputable section

variable {n k : ℕ}

theorem conjugate_prefix_near (k : ℕ) (x : Vec (n+k)) {U : Set (Vec (n+k))}
    (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (x ∘ Fin.castAdd k), (∃ σ : ArithmeticAut, y = σ ∘ (x ∘ Fin.castAdd k)) →
      ∃ σ : ArithmeticAut, y = σ ∘ (x ∘ Fin.castAdd k) ∧ σ ∘ x ∈ U := by
  induction k with
  | zero =>
    change ∀ᶠ y in 𝓝 x, (∃ σ : ArithmeticAut, y = σ ∘ x) →
      ∃ σ : ArithmeticAut, y = σ ∘ x ∧ σ ∘ x ∈ U
    filter_upwards [hU] with y hy he
    obtain ⟨σ,rfl⟩ := he
    exact ⟨σ,rfl,hy⟩
  | succ k ih =>
    let w : Vec (n+k) := Fin.init x
    let z := x (Fin.last (n+k))
    let f : Vec (n+k) × ℂ → Vec (n+(k+1)) := fun t => Fin.snoc t.1 t.2
    have hf : Continuous f := by
      apply continuous_pi
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [f,Fin.snoc_last] using (continuous_snd : Continuous (Prod.snd : Vec (n+k) × ℂ → ℂ))
      · simpa only [f,Fin.snoc_castSucc,Function.comp_def] using
          ((continuous_apply j).comp (continuous_fst : Continuous (Prod.fst : Vec (n+k) × ℂ → Vec (n+k))))
    have he : f (w,z) = x := Fin.snoc_init_self x
    obtain ⟨B,hB,A,hA,h⟩ := mem_nhds_prod_iff.mp ((hf.tendsto (w,z)) (he.symm ▸ hU))
    have hh := ih w (inter_mem hB (conjugate_cons_near w z hA))
    have hw : w ∘ Fin.castAdd k = x ∘ Fin.castAdd (k+1) := rfl
    rw [hw] at hh
    filter_upwards [hh] with y hy horb
    obtain ⟨σ,hσ,hb,hl⟩ := hy horb
    obtain ⟨τ,hτ,ha⟩ := hl ⟨σ,rfl⟩
    have ht : f (σ ∘ w,τ z) = τ ∘ x := by
      rw [hτ]
      exact Fin.snoc_init_self (τ ∘ x)
    refine ⟨τ,?_,ht ▸ h (show (σ ∘ w,τ z) ∈ B ×ˢ A from ⟨hb,ha⟩)⟩
    exact hσ.trans (congrArg (fun b : Vec (n+k) => b ∘ Fin.castAdd k) hτ)

theorem conjugate_append_near (w : Vec n) (v : Vec k) {U : Set (Vec (n+k))}
    (hU : U ∈ 𝓝 (Fin.append w v)) :
    ∀ᶠ y in 𝓝 w, (∃ σ : ArithmeticAut, y = σ ∘ w) →
      ∃ σ : ArithmeticAut, y = σ ∘ w ∧ σ ∘ Fin.append w v ∈ U := by
  have he : Fin.append w v ∘ Fin.castAdd k = w := funext fun i => Fin.append_left _ _ i
  simpa only [he] using conjugate_prefix_near k (Fin.append w v) hU

theorem conjugate_projection_near (x : Vec k) (π : Fin n → Fin k) {U : Set (Vec k)}
    (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (x ∘ π), (∃ σ : ArithmeticAut, y = σ ∘ (x ∘ π)) →
      ∃ σ : ArithmeticAut, y = σ ∘ (x ∘ π) ∧ σ ∘ x ∈ U := by
  let b := Fin.append (x ∘ π) x
  let f := fun t : Vec (n+k) => t ∘ Fin.natAdd n
  have hf : Continuous f := continuous_pi fun i => continuous_apply (Fin.natAdd n i)
  have he : f b = x := funext fun i => Fin.append_right _ _ i
  have h := conjugate_append_near (x ∘ π) x ((hf.tendsto b) (he.symm ▸ hU))
  filter_upwards [h] with y hy horb
  obtain ⟨σ,hσ,hs⟩ := hy horb
  change σ ∘ f b ∈ U at hs
  rw [he] at hs
  exact ⟨σ,hσ,hs⟩

end
end ZilberPink.Specialization
