import ZilberPink.Spectrum.Local.Norms
import ZilberPink.Spectrum.Parity.Signs
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
# Transferring a decomposition under tensor restrictions

In the shared-label argument of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*, §A8, a restriction may depend
on the proposed error. To iterate the construction one needs
the same error bound with arbitrary extra tensor factors.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι : Type} {K : Type*}

def Raw.replace (X : Raw ι K) (E : X.Index → K) : Raw ι K := {X with val := E}

def Raw.rest [Field K] (X : Raw ι K) (E : X.Index → K) : Raw ι K := X.replace (X.val - E)

namespace LocalNorm
variable [Fintype ι] [DecidableEq ι] [Field K] (N : LocalNorm ι K)

/-- The output remainder is a restriction of the input remainder. -/
def Transfer (X Y : Raw ι K) (c : ℝ) : Prop :=
  ∀ E : X.Index → K, ∃ F : Y.Index → K, (Y.rest F).Restr (X.rest E) ∧
    N.norm (Y.replace F) ≤ c * N.norm (X.replace E)

/-- The error may couple the two factors in the product format. -/
def Contracts (X Y : Raw ι K) (c : ℝ) : Prop :=
  ∀ D : Raw ι K, N.Transfer (X.times D) (Y.times D) c

variable {X Y Z X' Y' : Raw ι K} {c d : ℝ}

private theorem reindex_error (h : X.Relabel Y) (E : X.Index → K) :
    ∃ F : Y.Index → K, (Y.rest F).Restr (X.rest E) ∧ N.norm (Y.replace F) = N.norm (X.replace E) := by
  obtain ⟨e,he⟩ := h.symm
  let F (y : Y.Index) := E (fun i => e i (y i))
  refine ⟨F, Raw.restr_of_val (fun i => e i) ?_, N.reindex _ _ e (fun _ => rfl)⟩
  exact fun y => congrArg (· - F y) (he y)

theorem Transfer.relabel (h : X.Relabel Y) : N.Transfer X Y 1 := by
  intro E
  obtain ⟨F,hr,he⟩ := reindex_error N h E
  exact ⟨F,hr,by rw [he, one_mul]⟩

theorem Contracts.relabel (h : X.Relabel Y) : N.Contracts X Y 1 :=
  fun D => Transfer.relabel N (h.times (.refl D))

private theorem norm_le_zero_iff (A : Raw ι K) : N.norm A ≤ 0 ↔ A.val = 0 := by
  rw [← not_lt, N.pos]
  simp only [not_exists, not_not, funext_iff, Pi.zero_apply]

variable {N}

theorem Transfer.restricts (h : N.Transfer X Y c) : Y.Restr X := by
  obtain ⟨F,hr,hF⟩ := h 0
  have h₀ : N.norm (X.replace 0) = 0 :=
    le_antisymm ((norm_le_zero_iff N _).mpr rfl) (N.nonneg _)
  rw [h₀, mul_zero] at hF
  have hf : F = 0 := (norm_le_zero_iff N _).mp hF
  simpa only [hf, Raw.rest, sub_zero, Raw.replace] using hr

theorem Transfer.cost (h : N.Transfer X Y c) : N.norm Y ≤ c * N.norm X := by
  obtain ⟨F,⟨M,hr⟩,hF⟩ := h X.val
  have he : Y.val = F := by
    funext y
    apply sub_eq_zero.mp
    simpa only [Raw.rest, Raw.replace, Pi.sub_apply, sub_self, mul_zero, Finset.sum_const_zero]
      using hr y
  rwa [← he] at hF

theorem Transfer.congr (h : N.Transfer X Y c) (hx : X'.Relabel X) (hy : Y'.Relabel Y) :
    N.Transfer X' Y' c := by
  intro E
  obtain ⟨E₁,h₁,he⟩ := reindex_error N hx E
  obtain ⟨F,h₂,hb⟩ := h E₁
  obtain ⟨F₁,h₃,hf⟩ := reindex_error N hy.symm F
  exact ⟨F₁,h₃.trans (h₂.trans h₁),by rwa [hf, ← he]⟩

theorem Transfer.trans (h : N.Transfer X Y c) (k : N.Transfer Y Z d) (hd : 0 ≤ d) :
    N.Transfer X Z (c*d) := by
  intro E
  obtain ⟨F,hr,hf⟩ := h E
  obtain ⟨G,hs,hg⟩ := k F
  refine ⟨G,hs.trans hr,hg.trans ?_⟩
  rw [mul_comm c d, mul_assoc]
  exact mul_le_mul_of_nonneg_left hf hd

namespace Contracts
open Raw.Relabel

theorem congr (h : N.Contracts X Y c) (hx : X'.Relabel X) (hy : Y'.Relabel Y) :
    N.Contracts X' Y' c :=
  fun D => (h D).congr (hx.times (.refl D)) (hy.times (.refl D))

theorem transfer (h : N.Contracts X Y c) : N.Transfer X Y c :=
  (h .one).congr (times_one X).symm (times_one Y).symm

theorem trans (h : N.Contracts X Y c) (k : N.Contracts Y Z d) (hd : 0 ≤ d) :
    N.Contracts X Z (c*d) :=
  fun D => (h D).trans (k D) hd

theorem times_right (h : N.Contracts X Y c) (B : Raw ι K) :
    N.Contracts (X.times B) (Y.times B) c :=
  fun D => (h (B.times D)).congr (times_assoc X B D) (times_assoc Y B D)

theorem times (h : N.Contracts X Y c) (k : N.Contracts X' Y' d) (hd : 0 ≤ d) :
    N.Contracts (X.times X') (Y.times Y') (c*d) :=
  (h.times_right X').trans ((k.times_right Y).congr (times_comm Y X') (times_comm Y Y')) hd

theorem power (h : N.Contracts X Y c) (hc : 0 ≤ c) (n : ℕ) :
    N.Contracts (X.power n) (Y.power n) (c^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact relabel N ((power_zero X).trans (power_zero Y).symm)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.times h hc).congr (power_succ X n) (power_succ Y n)

end Contracts
end LocalNorm
end
end ZilberPink.Spectrum

/-!
## Local parity tests on grouped legs

Each check sees only the bits assigned to its own site. For a
restoring test, every internal sign vector and check right-hand
side gives the same output up to external flips and signs.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
variable {A B C : Type} {K : Type*}

abbrev Bundle (f : A → C) (c : C) := {a // f a = c} → ZMod 2

def pull (f : A → C) (x : bits A) (c : C) : Bundle f c := fun a => x a

abbrev Test (f : A → C) (g : B → C) := ∀ c, Bundle f c → Bundle g c → ZMod 2

def query {f : A → C} {g : B → C} (t : Test f g) (xy : bits A × bits B) : bits C :=
  fun c => t c (pull f xy.1 c) (pull g xy.2 c)

variable [Fintype A] [DecidableEq A] [DecidableEq C]

def wire (f : A → C) (X : bits A → K) : Raw C K :=
  Raw.merge f ⟨fun _ => ZMod 2, X⟩

variable [Fintype B] [Fintype C] [Field K]

def Restores {f : A → C} {g : B → C} (t : Test f g) (X : bits A → K) (Y : bits B → K) : Prop :=
  ∀ (sign : bits A) (flip : bits C), ∃ (p a : bits B) (b : K), b^2 = 1 ∧
    ∀ y, Y y = b * paritySign K a y * G (query t) (fun (_ : Unit) => X) sign flip () (y+p)

end
end ZilberPink.Spectrum.Parity

/-!
## Implementing grouped parity checks by legwise maps

Every check acts only on its own two bundles of bits. The
product of the legwise matrices acts on every spectator slice
by the same signed sum. Apply this to the input and to an
arbitrary proposed error, then subtract.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
variable {A B C : Type} {K : Type*} [Field K]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Separate spectator coordinates from the grouped bits. -/
def slice (f : A → C) (X : bits A → K) (D : Raw C K) :
    D.Index × bits A ≃ ((wire f X).times D).Index where
  toFun u c := (pull f u.2 c, u.1 c)
  invFun u := ((fun c => (u c).2), (fun a => (u (f a)).1 ⟨a,rfl⟩))
  left_inv _ := rfl
  right_inv u := by
    funext c
    refine Prod.ext ?_ rfl
    funext a
    obtain ⟨a, rfl⟩ := a
    rfl

omit [DecidableEq A] in
private theorem bundle_sign (f : A → C) (s x : bits A) :
    ∏ c, paritySign K (pull f s c) (pull f x c) = paritySign K s x :=
  Fintype.prod_fiberwise f (fun i => if s i ≠ 0 ∧ x i ≠ 0 then (-1:K) else 1)

variable [Nonempty C] {f : A → C} {g : B → C} {t : Test f g} {X : bits A → K} {Y : bits B → K}

/-- For each choice of signs and right-hand side, a single
legwise map restores the tensor and transforms the error. -/
theorem Restores.transfer (h : Restores t X Y) (D : Raw C K)
    (E : ((wire f X).times D).Index → K) (s : bits A) (r : bits C) :
    ∃ (p a : bits B) (b : K) (F : ((wire g Y).times D).Index → K),
      b^2 = 1 ∧ (((wire g Y).times D).rest F).Restr (((wire f X).times D).rest E) ∧
      ∀ d y, F (slice g Y D (d,y)) = b * paritySign K a y *
        G (query t) (fun u x => E (slice f X D (u,x))) s r d (y+p) := by
  classical
  obtain ⟨p,a,b,hb,hy⟩ := h s r
  let U := (wire f X).times D
  let V := (wire g Y).times D
  let c₀ := Classical.arbitrary C
  let m (c : C) (v : Bundle g c × D.site c) (u : Bundle f c × D.site c) :=
    if u.2 = v.2 ∧ t c u.1 (v.1 + pull g p c) = r c then
      (if c = c₀ then b else 1) * paritySign K (pull g a c) v.1 * paritySign K (pull f s c) u.1 else 0
  have hm (d e : D.Index) (y : bits B) (x : bits A) :
      ∏ c, m c (slice g Y D (d,y) c) (slice f X D (e,x) c) =
        if e = d ∧ query t (x,y+p) = r then b * paritySign K a y * paritySign K s x else 0 := by
    change (∏ c, if e c = d c ∧ query t (x,y+p) c = r c then
      (if c = c₀ then b else 1) * paritySign K (pull g a c) (pull g y c) *
        paritySign K (pull f s c) (pull f x c) else 0) = _
    rw [Fintype.prod_ite_zero]
    simp only [forall_and, ← funext_iff, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ↓reduceIte, bundle_sign]
  let act (H : U.Index → K) (v : V.Index) := ∑ u, (∏ c, m c (v c) (u c)) * H u
  have hact (H : U.Index → K) (d : D.Index) (y : bits B) :
      act H (slice g Y D (d,y)) = b * paritySign K a y *
        G (query t) (fun u x => H (slice f X D (u,x))) s r d (y+p) := by
    unfold act
    rw [← (slice f X D).sum_comp, Fintype.sum_prod_type]
    simp only [hm, ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have heq (v : V.Index) : V.val v = act U.val v := by
    obtain ⟨⟨d,y⟩,rfl⟩ := (slice g Y D).surjective v
    rw [hact]
    change Y y * D.val d = b * paritySign K a y *
      G (query t) (fun u x => X x * D.val u) s r d (y+p)
    rw [hy, mul_assoc]
    simp only [G, Finset.sum_mul, ite_mul, zero_mul, mul_assoc]
  refine ⟨p,a,b,act E,hb,⟨m,fun v => ?_⟩,hact E⟩
  change V.val v - act E v = act (U.val-E) v
  rw [heq]
  simp only [act, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end
end ZilberPink.Spectrum.Parity

/-!
## Local parity contractions

In the shared-label construction of §A8 in OpenAI's *Adelic
comparison for tensors and Hodge filtrations*, choose a single
pair of signs and check values for all the spectator indices.
The archimedean error estimate uses the joint second moment.
An ultrametric bound holds for any choice.
-/

namespace ZilberPink.Spectrum.Parity
noncomputable section
variable {A B C : Type} {K : Type*} [Field K]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

private theorem abs_unit (v : AbsoluteValue K ℝ) {b : K} (h : b^2 = 1) : v b = 1 := by
  have he : (v b)^2 = 1 := by rw [← map_pow, h, map_one]
  nlinarith only [he,v.nonneg b]

private theorem slice_norm (σ : K →+* ℂ) (f : A → C) (X : bits A → K) (D : Raw C K)
    (E : ((wire f X).times D).Index → K) :
    (LocalNorm.archimedean σ).norm (((wire f X).times D).replace E) =
      Real.sqrt (∑ d, ∑ x, ‖σ (E (slice f X D (d,x)))‖^2) := by
  rw [LocalNorm.archimedean_norm]
  change Real.sqrt (∑ u, ‖σ (E u)‖^2) = _
  rw [← (slice f X D).sum_comp, Fintype.sum_prod_type]

variable [Nonempty C] {f : A → C} {g : B → C} {t : Test f g} {X : bits A → K} {Y : bits B → K}

/-- The bound is uniform in the spectator tensor and in the error
on the entire product format. -/
theorem Restores.archimedean (h : Restores t X Y) (σ : K →+* ℂ) :
    (LocalNorm.archimedean σ).Contracts (wire f X) (wire g Y)
      (Real.sqrt ((2:ℝ)^Fintype.card B / 2^Fintype.card C)) := by
  intro D E
  let U d x := σ (E (slice f X D (d,x)))
  obtain ⟨s,r,hb⟩ := second_moment (query t) U
  obtain ⟨p,a,b,F,hu,hr,hF⟩ := h.transfer D E s r
  refine ⟨F,hr,?_⟩
  have hnorm (d : D.Index) (y : bits B) :
      ‖σ (F (slice g Y D (d,y)))‖ = ‖G (query t) U s r d (y+p)‖ := by
    have h₁ : ‖σ b‖ = 1 := abs_unit (NumberField.place σ) hu
    have h₂ : ‖σ (paritySign K a y)‖ = 1 := abs_unit (NumberField.place σ) (paritySign_sq K a y)
    rw [hF, map_mul, map_mul, norm_mul, norm_mul, h₁, h₂, one_mul, one_mul, map_G]
  have hsum (d : D.Index) : ∑ y, ‖σ (F (slice g Y D (d,y)))‖^2 = ∑ y, ‖G (query t) U s r d y‖^2 := by
    simp_rw [hnorm]
    exact Equiv.sum_comp (Equiv.addRight p) (fun y => ‖G (query t) U s r d y‖^2)
  rw [slice_norm, slice_norm, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  simp_rw [hsum]
  exact hb

/-- At an ultrametric place the maximum of the entry norms
cannot increase, including on the empty spectator format. -/
theorem Restores.maximum (h : Restores t X Y) (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    (LocalNorm.maximum v).Contracts (wire f X) (wire g Y) 1 := by
  intro D E
  obtain ⟨p,a,b,F,hu,hr,hF⟩ := h.transfer D E 0 0
  refine ⟨F,hr,?_⟩
  rw [one_mul]
  let H := ((wire f X).times D).replace E
  have hH := (LocalNorm.maximum v).nonneg H
  apply LocalNorm.maximum_le v _ hH
  intro z
  obtain ⟨⟨d,y⟩,rfl⟩ := (slice g Y D).surjective z
  change v (F (slice g Y D (d,y))) ≤ _
  rw [hF, map_mul, map_mul, abs_unit v hu, abs_unit v (paritySign_sq K a y), one_mul, one_mul]
  unfold G
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans ((Finset.sup'_le_iff _ _).mpr ?_)
  intro x _
  split_ifs
  · rw [map_mul,abs_unit v (paritySign_sq K 0 x),one_mul]
    exact (LocalNorm.maximum v).entry_le H (slice f X D (d,x))
  · rwa [map_zero]

end
end ZilberPink.Spectrum.Parity
