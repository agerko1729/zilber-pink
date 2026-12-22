import ZilberPink.ModularCurves.PlaneHeight

/-!
# Height comparisons on triples and disjoint pairs

Only moving coordinates count. No pair of coordinates selected
at the same time may lie in a fixed Hecke correspondence. Each triple needs one
comparison. Each pair of disjoint matches needs a comparison
on at least one of its two edges. The equations and their
orientations can be chosen separately.
-/

namespace ZilberPink.IncidenceCount

open Set
noncomputable section

theorem HeightGap.On.finite_extra {R S : ℂ → ℂ → Prop} (h : HeightGap.On R)
    (he : {p : ℂ × ℂ | S p.1 p.2 ∧ ¬R p.1 p.2}.Finite) : HeightGap.On S := by
  obtain ⟨C,hC,E,hE,h⟩ := h
  refine ⟨C,hC,_,hE.union he,fun x y hx hy hs hn => h x y hx hy ?_ (fun h => hn (.inl h))⟩
  exact by_contra fun hr => hn (.inr ⟨hs,hr⟩)

/-- The degree in the second variable exceeds that in the first. -/
def Plane.Asymmetric (R : ℂ → ℂ → Prop) :=
  ∃ P : Polynomial (Polynomial ℂ), Irreducible P ∧
    (∀ i, (P.coeff i).natDegree < P.natDegree) ∧
    ∀ x y, R x y → PlaneZeros.eval P x y = 0

theorem Plane.Asymmetric.heightGap {R : ℂ → ℂ → Prop} (h : Plane.Asymmetric R) :
    HeightGap.On R := by
  obtain ⟨P,hp,hd,he⟩ := h
  exact (Plane.gap P hp hd).mono he


namespace HeightGap

variable {X I : Type} (u : X → I → ℂ) (A : Set X)

def Moving (i : I) := ¬∃ v, ∀ x ∈ A, u x i = v
/-- No single Hecke correspondence contains the projected tuple. -/
def Independent (i j : I) :=
  ∀ N : ℕ, 0 < N → ∃ x ∈ A, ¬Legendre.CM.Correspondence N (u x i) (u x j)

def Values (i j : I) (y z : ℂ) := ∃ x ∈ A, u x i = y ∧ u x j = z
def Active {n : ℕ} (e : Fin n → I) :=
  (∀ i, Moving u A (e i)) ∧ ∀ i j, i ≠ j → Independent u A (e i) (e j)

/-- Among independent moving coordinates the untested pairs
contain neither a triangle nor two disjoint edges. -/
def Covers (R : I → I → Prop) :=
  (∀ e : Fin 3 → I, Active u A e → ∃ i j, i ≠ j ∧ R (e i) (e j)) ∧
  (∀ e : Fin 4 → I, Active u A e → R (e 0) (e 1) ∨ R (e 2) (e 3))

def Tests := Covers u A (fun i j => On (Values u A i j))

def Asymmetric (i j : I) :=
  Plane.Asymmetric (Values u A i j) ∨ Plane.Asymmetric (Values u A j i)

variable {u A} {R S : I → I → Prop}

open Legendre in
private theorem correspondence_diag (v : ℂ) : CM.Correspondence 1 v v := by
  obtain ⟨x,h₀,h₁,rfl⟩ := exists_jInvariant v
  have h := Patch.covers h₀ h₁
  let z := (Patch.pick x).value x
  have he : Delta.J z + 768 = jInvariant x := Delta.J_patch _ h
  have hf : CM.frac 1 z = z := by simp [CM.frac,CM.row]
  refine ⟨z,(Patch.pick x).positive_value h,he,1,by simp,?_⟩
  rwa [hf]

theorem Independent.unequal {i j : I} (h : Independent u A i j) :
    ∃ x ∈ A, u x i ≠ u x j := by
  obtain ⟨x,hx,hn⟩ := h 1 one_pos
  exact ⟨x,hx,fun he => hn (he ▸ correspondence_diag _)⟩

theorem Covers.mono (h : Covers u A R)
    (hr : ∀ i j, Moving u A i → Moving u A j → Independent u A i j → R i j → S i j) :
    Covers u A S := by
  have hu {n : ℕ} {e : Fin n → I} (he : Active u A e) {i j : Fin n} (hij : i ≠ j) :=
    hr (e i) (e j) (he.1 i) (he.1 j) (he.2 i j hij)
  constructor
  · intro e he
    obtain ⟨i,j,hij,h'⟩ := h.1 e he
    exact ⟨i,j,hij,hu he hij h'⟩
  exact fun e he => (h.2 e he).imp (hu he (by decide)) (hu he (by decide))

theorem Tests.of_asymmetric (h : Covers u A (Asymmetric u A)) : Tests u A := by
  apply h.mono
  intro i j _ _ _ h
  rcases h with h|h
  · exact h.heightGap
  exact h.heightGap.swap.mono (by rintro _ _ ⟨x,hx,hi,hj⟩;exact ⟨x,hx,hj,hi⟩)

/-- All missing comparisons may be incident to a single
coordinate, which can occur more than once in the tuple. -/
theorem Covers.off_one (B : Set I) (hB : ∀ i ∈ B, ∀ j ∈ B, ¬Independent u A i j)
    (h : ∀ i j, Moving u A i → Moving u A j → Independent u A i j → i ∉ B → j ∉ B → R i j) :
    Covers u A R := by
  have hb {n : ℕ} {e : Fin n → I} (he : Active u A e) {i j : Fin n} (hi : e i ∈ B) (hn : i ≠ j) :
      e j ∉ B := fun hj => hB _ hi _ hj (he.2 i j hn)
  have hp {n : ℕ} {e : Fin n → I} (he : Active u A e) (i j : Fin n) (hn : i ≠ j) :=
    h (e i) (e j) (he.1 i) (he.1 j) (he.2 i j hn)
  constructor
  · intro e he
    by_cases hi : e 0 ∈ B
    · exact ⟨1,2,by decide,hp he 1 2 (by decide) (hb he hi (by decide)) (hb he hi (by decide))⟩
    by_cases hj : e 1 ∈ B
    · exact ⟨0,2,by decide,hp he 0 2 (by decide) hi (hb he hj (by decide))⟩
    exact ⟨0,1,by decide,hp he 0 1 (by decide) hi hj⟩
  intro e he
  by_cases hi : e 0 ∈ B
  · exact .inr (hp he 2 3 (by decide) (hb he hi (by decide)) (hb he hi (by decide)))
  by_cases hj : e 1 ∈ B
  · exact .inr (hp he 2 3 (by decide) (hb he hj (by decide)) (hb he hj (by decide)))
  exact .inl (hp he 0 1 (by decide) hi hj)

variable {Y J : Type} {v : Y → J → ℂ} {B : Set Y} {f : J → I}

structure Transfer (u : X → I → ℂ) (A : Set X) (v : Y → J → ℂ) (B : Set Y) (f : J → I) : Prop where
  move : ∀ i, Moving v B i → Moving u A (f i)
  independent : ∀ i j, Independent v B i j → Independent u A (f i) (f j)
  gap : ∀ i j, On (Values u A (f i) (f j)) → On (Values v B i j)

theorem Transfer.tests (h : Transfer u A v B f) (ht : Tests u A) : Tests v B := by
  have he {n : ℕ} {e : Fin n → J} (he : Active v B e) : Active u A (f ∘ e) :=
    ⟨fun i => h.move _ (he.1 i),fun i j hij => h.independent _ _ (he.2 i j hij)⟩
  constructor
  · intro e ha
    obtain ⟨i,j,hij,h'⟩ := ht.1 _ (he ha)
    exact ⟨i,j,hij,h.gap _ _ h'⟩
  exact fun e ha => (ht.2 _ (he ha)).imp (h.gap _ _) (h.gap _ _)

theorem Transfer.pullback (h : ∀ y ∈ B, ∃ x ∈ A, ∀ i, v y i = u x (f i)) :
    Transfer u A v B f where
  move i hi := by
    rintro ⟨c,hc⟩
    apply hi
    refine ⟨c,fun y hy => ?_⟩
    obtain ⟨x,hx,he⟩ := h y hy
    rw [he,hc x hx]
  independent i j hd N hN := by
    obtain ⟨y,hy,hn⟩ := hd N hN
    obtain ⟨x,hx,he⟩ := h y hy
    exact ⟨x,hx,by rwa [←he,←he]⟩
  gap i j hg := by
    apply hg.mono
    rintro _ _ ⟨y,hy,rfl,rfl⟩
    obtain ⟨x,hx,he⟩ := h y hy
    exact ⟨x,hx,(he i).symm,(he j).symm⟩

/-- We can add finitely many omitted points. Constancy and
fixed Hecke correspondences must also pass to the closure. -/
theorem Transfer.closure [TopologicalSpace Y] (g : X → Y)
    (hc : ∀ i c, IsClosed {y | v y i = c})
    (he : ∀ i j N, 0 < N → IsClosed {y | Legendre.CM.Correspondence N (v y i) (v y j)})
    (hu : ∀ x ∈ A, ∀ i, v (g x) i = u x (f i)) (hd : B ⊆ closure (g '' A))
    (hf : (B \ g '' A).Finite) : Transfer u A v B f where
  move i hi := by
    rintro ⟨c,h⟩
    apply hi
    refine ⟨c,hd.trans (closure_minimal ?_ (hc i c))⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (hu x hx i).trans (h x hx)
  independent i j hh N hN := by
    by_contra! h
    have h' : B ⊆ {y | Legendre.CM.Correspondence N (v y i) (v y j)} := by
      refine hd.trans (closure_minimal ?_ (he i j N hN))
      rintro _ ⟨x,hx,rfl⟩
      change Legendre.CM.Correspondence N (v (g x) i) (v (g x) j)
      rw [hu x hx i,hu x hx j]
      exact h x hx
    obtain ⟨y,hy,hn⟩ := hh N hN
    exact hn (h' hy)
  gap i j hg := by
    apply hg.finite_extra
    apply (hf.image (fun y => (v y i,v y j))).subset
    rintro ⟨a,b⟩ ⟨⟨y,hy,rfl,rfl⟩,hne⟩
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact hne ⟨x,hx,(hu x hx i).symm,(hu x hx j).symm⟩

end HeightGap
end
end ZilberPink.IncidenceCount
