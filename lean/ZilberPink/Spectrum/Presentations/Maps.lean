import ZilberPink.Spectrum.Presentations.System

/-!
# Linear maps between typed variables

Only variables of the same type can be combined. The bound
on each coefficient survives horizontal or vertical concatenation
of the coefficient matrices. This gives the comparison maps
used in §B2 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section
variable {γ : Type} {X μ ν ρ : γ → Type}

abbrev Inputs (X μ : γ → Type) := ∀ t, μ t → X t → ℂ

def both (x : Inputs X μ) (y : Inputs X ν) : Inputs X (fun t => μ t ⊕ ν t) :=
  fun t => Sum.elim (x t) (y t)

def left (z : Inputs X (fun t => μ t ⊕ ν t)) : Inputs X μ := fun t i => z t (.inl i)

def right (z : Inputs X (fun t => μ t ⊕ ν t)) : Inputs X ν := fun t i => z t (.inr i)

theorem both_parts (z : Inputs X (fun t => μ t ⊕ ν t)) : both (left z) (right z) = z := by
  funext t i
  cases i <;> rfl

variable [∀ t, Fintype (μ t)]

def Uniform (b : ℝ) (f : Inputs X μ → Inputs X ν) : Prop :=
  ∃ c : Link μ ν → ℂ, (∀ l, ‖c l‖ ≤ b) ∧
    ∀ z t j x, f z t j x = ∑ i : μ t, c ⟨t,i,j⟩ * z t i x

variable {b : ℝ}

theorem uniform_zero (hb : 0 ≤ b) : Uniform b (fun _ : Inputs X μ => (0 : Inputs X ν)) :=
  ⟨0, by simpa using fun _ : Link μ ν => hb, by simp⟩

theorem uniform_scalar (c : ℂ) (hc : ‖c‖ ≤ b) : Uniform b (fun z : Inputs X μ => c • z) := by
  classical
  refine ⟨fun l => if l.2.1 = l.2.2 then c else 0,fun l => ?_,fun z t j x => ?_⟩
  · dsimp only
    split_ifs
    · exact hc
    simpa using (norm_nonneg c).trans hc
  simp [ite_mul]

theorem uniform_id : Uniform 1 (fun z : Inputs X μ => z) := by
  simpa only [one_smul] using uniform_scalar (X:=X) (μ:=μ) 1 norm_one.le

theorem Uniform.fork {f : Inputs X μ → Inputs X ν} {g : Inputs X μ → Inputs X ρ}
    (hf : Uniform b f) (hg : Uniform b g) : Uniform b (fun x => both (f x) (g x)) := by
  obtain ⟨c,hc,he⟩ := hf
  obtain ⟨d,hd,hh⟩ := hg
  refine ⟨fun l => Sum.elim (fun j => c ⟨l.1,l.2.1,j⟩) (fun j => d ⟨l.1,l.2.1,j⟩) l.2.2,?_,?_⟩
  · rintro ⟨t,i,j|j⟩
    · exact hc _
    exact hd _
  rintro z t (j|j) x
  · exact he _ _ _ _
  exact hh _ _ _ _

theorem Uniform.collect [∀ t, Fintype (ν t)] {f : Inputs X μ → Inputs X ρ}
    {g : Inputs X ν → Inputs X ρ} (hf : Uniform b f) (hg : Uniform b g) :
    Uniform b (fun z => f (left z) + g (right z)) := by
  obtain ⟨c,hc,he⟩ := hf
  obtain ⟨d,hd,hh⟩ := hg
  refine ⟨fun l => Sum.elim (fun i => c ⟨l.1,i,l.2.2⟩) (fun i => d ⟨l.1,i,l.2.2⟩) l.2.1,?_,?_⟩
  · rintro ⟨t,i|i,j⟩
    · exact hc _
    exact hd _
  intro z t j x
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (he (left z) t j x) (hh (right z) t j x)


private theorem Uniform.on_left [∀ t, Fintype (ν t)] {f : Inputs X μ → Inputs X ρ} (hf : Uniform 1 f) :
    Uniform 1 (fun z : Inputs X (fun t => μ t ⊕ ν t) => f (left z)) := by
  simpa only [add_zero] using hf.collect (uniform_zero (μ:=ν) zero_le_one)

private theorem Uniform.on_right [∀ t, Fintype (ν t)] {f : Inputs X ν → Inputs X ρ} (hf : Uniform 1 f) :
    Uniform 1 (fun z : Inputs X (fun t => μ t ⊕ ν t) => f (right z)) := by
  simpa only [zero_add] using (uniform_zero (μ:=μ) zero_le_one).collect hf

namespace System
variable {γ : Type} [Fintype γ] {X : γ → Type} [∀ t, Fintype (X t)] {V : Type} [Fintype V]
    {A B C D : System X V}

theorem act_zero (A : System X V) : A.act 0 0 := by
  change A.rows.mulVec 0 = _
  rw [Matrix.mulVec_zero]
  funext i
  cases i <;> rfl

theorem act_add {x y : Inputs X A.μ} {p q : V → ℂ} (hx : A.act x p) (hy : A.act y q) :
    A.act (x+y) (p+q) := by
  change A.rows.mulVec ((fun i => x i.1.1 i.1.2 i.2) + (fun i => y i.1.1 i.1.2 i.2)) = _
  rw [Matrix.mulVec_add,hx,hy]
  funext i
  cases i <;> simp

theorem act_smul {x : Inputs X A.μ} {p : V → ℂ} (hx : A.act x p) (c : ℂ) :
    A.act (c • x) (c • p) := by
  change A.rows.mulVec (c • fun i => x i.1.1 i.1.2 i.2) = _
  rw [Matrix.mulVec_smul,hx]
  funext i
  cases i <;> simp

/-- A map on solutions with one scalar per pair of variables of the same type. -/
def Literal (A B : System X V) (b : ℝ) : Prop :=
  ∃ f : Inputs X A.μ → Inputs X B.μ, Uniform b f ∧ ∀ z y, A.act z y → B.act (f z) y

theorem Literal.refl (A : System X V) : Literal A A 1 :=
  ⟨_, uniform_id,fun _ _ h => h⟩

theorem Literal.preserves {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (E : γ → κ → Type) [∀ t j, Fintype (E t j)] (T : ∀ t, Matrix (X t) (∀ j, E t j) ℂ)
    {r : ℝ} (h : Literal A B r) :
    ∃ c : Link A.μ B.μ → ℂ, (∀ l, ‖c l‖ ≤ r) ∧
      Preserves (combination (transfer X E T A.μ B.μ) c) A.rows B.rows := by
  obtain ⟨f,⟨c,hc,he⟩,hf⟩ := h
  refine ⟨c,hc,fun x hx => ?_⟩
  let z : Inputs X A.μ := fun t i j => x ⟨⟨t,i⟩,j⟩
  let y := (A.rows.submatrix Sum.inr id).mulVec x
  have ha : A.act z y := by
    funext i
    cases i with
    | inl i => exact congrFun hx i
    | inr i => rfl
  have hb := hf z y ha
  have hg : (combination (transfer X E T A.μ B.μ) c).mulVec x =
      fun i => f z i.1.1 i.1.2 i.2 := by
    funext ⟨⟨t,j⟩,u⟩
    exact (combination_transfer X E T A.μ B.μ c x t j u).trans (he z t j u).symm
  rw [hg]
  exact ⟨funext fun i => congrFun hb (.inl i),funext fun i => congrFun hb (.inr i)⟩

private theorem act_join_parts {x : Inputs X (A.join B).μ} {y : V → ℂ} (h : (A.join B).act x y) :
    ∃ p q, A.act (left x) p ∧ B.act (right x) q ∧ p+q = y := by
  rw [← both_parts x] at h
  exact (act_join A B _ _ y).mp h

private theorem act_meet_parts {x : Inputs X (A.meet B).μ} {y : V → ℂ} (h : (A.meet B).act x y) :
    A.act (left x) y ∧ B.act (right x) y := by
  rw [← both_parts x] at h
  exact (act_meet A B _ _ y).mp h

namespace Literal

theorem left_join (A B : System X V) : Literal A (A.join B) 1 :=
  ⟨fun x => both x 0,uniform_id.fork (uniform_zero zero_le_one),
    fun _ y hx => (act_join A B _ _ y).mpr ⟨y,0,hx,B.act_zero,add_zero _⟩⟩

theorem right_join (A B : System X V) : Literal B (A.join B) 1 :=
  ⟨fun x => both 0 x,(uniform_zero zero_le_one).fork uniform_id,
    fun _ y hx => (act_join A B _ _ y).mpr ⟨0,y,A.act_zero,hx,zero_add _⟩⟩

theorem meet_left (A B : System X V) : Literal (A.meet B) A 1 :=
  ⟨left,uniform_id.on_left,fun _ _ hx => (act_meet_parts hx).1⟩

theorem meet_right (A B : System X V) : Literal (A.meet B) B 1 :=
  ⟨right,uniform_id.on_right,fun _ _ hx => (act_meet_parts hx).2⟩

theorem join_le (ha : Literal A C 1) (hb : Literal B C 1) : Literal (A.join B) C 1 := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hb
  refine ⟨_,hf.collect hg,fun x y hx => ?_⟩
  obtain ⟨p,q,hp,hq,rfl⟩ := act_join_parts hx
  exact act_add (ef _ _ hp) (eg _ _ hq)

theorem le_meet (ha : Literal C A 1) (hb : Literal C B 1) : Literal C (A.meet B) 1 := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hb
  exact ⟨_,hf.fork hg,fun _ y hx => (act_meet A B _ _ y).mpr ⟨ef _ _ hx,eg _ _ hx⟩⟩

theorem join_mono (ha : Literal A C 1) (hb : Literal B D 1) : Literal (A.join B) (C.join D) 1 := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hb
  refine ⟨_,hf.on_left.fork hg.on_right,fun x y hx => ?_⟩
  obtain ⟨p,q,hp,hq,hy⟩ := act_join_parts hx
  exact (act_join C D _ _ y).mpr ⟨p,q,ef _ _ hp,eg _ _ hq,hy⟩

theorem meet_mono (ha : Literal A C 1) (hb : Literal B D 1) : Literal (A.meet B) (C.meet D) 1 := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hb
  refine ⟨_,hf.on_left.fork hg.on_right,fun x y hx => ?_⟩
  obtain ⟨hp,hq⟩ := act_meet_parts hx
  exact (act_meet C D _ _ y).mpr ⟨ef _ _ hp,eg _ _ hq⟩

private theorem act_unscale {a : ℝ} {z : Inputs X A.μ} {y : V → ℂ} :
    (A.scale a).act z y ↔ A.act z ((Real.exp (-a) : ℂ) • y) := by
  rw [← A.act_scale z ((Real.exp (-a) : ℂ) • y) a,smul_smul,← Complex.ofReal_mul,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_smul]

theorem scale {b : ℝ} (h : Literal A B b) (a : ℝ) : Literal (A.scale a) (B.scale a) b := by
  obtain ⟨f,hf,ef⟩ := h
  exact ⟨f,hf,fun z _ hx => act_unscale.mpr (ef z _ (act_unscale.mp hx))⟩

theorem scale_order (A : System X V) {a b : ℝ} (h : a ≤ b) :
    Literal (A.scale a) (A.scale b) 1 := by
  let c := (Real.exp (a-b) : ℂ)
  have hc : ‖c‖ ≤ 1 := by
    simpa only [c,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)
  refine ⟨fun z => c • z,uniform_scalar c hc,fun z y hx => act_unscale.mpr ?_⟩
  have he := act_smul (act_unscale.mp hx) c
  have ha : c*(Real.exp (-a) : ℂ) = Real.exp (-b) := by
    rw [show c = (Real.exp (a-b):ℂ) from rfl,← Complex.ofReal_mul,← Real.exp_add,
      show a-b+ -a = -b by ring]
  rwa [smul_smul,ha] at he

end Literal

end System
end
end ZilberPink.Spectrum.Presentation
