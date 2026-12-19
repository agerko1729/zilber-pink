import ZilberPink.BelyiBridge

/-!
# Compressing finitely many rational values to zero and one
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

def castSet (S : Finset ℚ) := (fun x : ℚ => (x:ℂ)) '' (S : Set ℚ)

private theorem triple {S : Finset ℚ} (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (hn : ¬ S ⊆ {0,1}) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < c ∧ c < b := by
  obtain ⟨x,hx,he⟩ := Finset.not_subset.mp hn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
  rcases lt_or_gt_of_ne he.1 with h | h
  · exact ⟨x,hx,1,h₁,0,h₀,h,zero_lt_one⟩
  rcases lt_or_gt_of_ne he.2 with k | k
  · exact ⟨0,h₀,1,h₁,x,hx,h,k⟩
  exact ⟨0,h₀,x,hx,1,h₁,zero_lt_one,k⟩

private theorem step {S : Finset ℚ} (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (hn : ¬ S ⊆ {0,1}) :
    ∃ (T : Finset ℚ) (p : Poly), T.card < S.card ∧ 0 ∈ T ∧ 1 ∈ T ∧ Pass p (castSet S) (castSet T) := by
  obtain ⟨a,ha,b,hb,c,hc,hu,hv⟩ := triple h₀ h₁ hn
  obtain ⟨p,hp,he,hf,hg,hh⟩ := exists_bridge hu hv
  let T := S.image p.eval
  have ht : T.card < S.card := lt_of_le_of_ne Finset.card_image_le
    (fun h => (hu.trans hv).ne (Finset.card_image_iff.mp h ha hb (he.trans hf.symm)))
  refine ⟨T,p,ht,he ▸ Finset.mem_image_of_mem p.eval ha,hg ▸ Finset.mem_image_of_mem p.eval hc,hp,?_⟩
  have hd {x : ℚ} (hx : x ∈ S) : value p (x:ℂ) ∈ castSet T :=
    ⟨p.eval x,Finset.mem_image_of_mem _ hx,(value_cast p x).symm⟩
  rintro _ ⟨x,(⟨z,hz,rfl⟩|hx),rfl⟩
  · exact hd hz
  rcases hh x hx with rfl | rfl | rfl
  · exact hd ha
  · exact hd hb
  · exact hd hc

theorem compress (k : ℕ) (S : Finset ℚ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (hk : S.card ≤ k) :
    ∃ p : Poly, Pass p (castSet S) {0,1} := by
  induction k generalizing S with
  | zero => exact ((Finset.card_pos.mpr ⟨0,h₀⟩).not_ge hk).elim
  | succ k ih =>
    by_cases h : S ⊆ {0,1}
    · refine ⟨X,identity ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      rcases Finset.mem_insert.mp (h hx) with rfl | he
      · simp
      simp [Finset.mem_singleton.mp he]
    obtain ⟨T,p,ht,h₀,h₁,hp⟩ := step h₀ h₁ h
    obtain ⟨q,hq⟩ := ih T h₀ h₁ (by omega)
    exact ⟨_,hp.comp hq⟩

end
end ZilberPink.Belyi
