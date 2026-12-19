import ZilberPink.CornerStepRay

/-! # The sharp determinant degree at every nearby translated face -/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Matrix Module NormedSpace WeightEstimate HodgeMinors Filter
open scoped Topology

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {τ : Equiv.Perm (Fin r)}

theorem corner_upper (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
    (S : FaceSystem N) (hτ : ∀ i, a (τ i) = w-a i) :
    ∀ᶠ x in 𝓝 (0 : Vec k × Vec d), ∀ I : Finset (Fin k), ∀ m : Fin k → ℕ, (∀ i, i ∈ I ↔ 0 < m i) →
      ∀ z : Vec k, (∀ i, if i ∈ I then 0 ≤ (z i).im else 0 < (z i).im) → freeze I (down z) = x.1 →
      ∀ p : ℤ, ∃ C : ℝ, ∀ᶠ n in atTop, ‖(StepFrame.matrix a τ p (action N (z+vertical n • index m) * F x)).det‖^2 ≤
        C * (height n)^(Corner.degree S w a p (F 0) I) := by
  filter_upwards [h.face_limit_weighted hn hF,h.face_dims hn hF S] with x hx hd I m hm z hz he p
  have hN := nilpotent_generator hn.commute hn.nilp (index m)
  obtain ⟨E⟩ := exists_chains (hn.rational_ray m) hN
  obtain ⟨b,M,hb⟩ := S.exists_adapted (T := [I]) (by simp)
  have ht : (S.chains I).level = E.level := funext (h.weighted_level hn hm _ _)
  have hh := hb I (List.mem_singleton_self I)
  rw [ht] at hh
  obtain ⟨C,hC⟩ := Corner.ray_bound E (hn.rational_ray m) hN hτ (hx I m hm z hz he E) hh p
  have hw := Corner.exponent_eq (S.chains I) (hd I m hm z hz he E) w p
  refine ⟨C,hC.mono fun n hC => ?_⟩
  rw [add_comm,action_add hn.commute,action_smul,mul_assoc,Corner.degree,← hw]
  exact hC

end ZilberPink.Coordinates.JointCusp.Pencils
