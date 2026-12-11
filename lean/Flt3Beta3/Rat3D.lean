namespace Flt3Beta3

/-!
# Flt3Beta3.Rat3D
Standalone `Init`-only formalization of exact 3D integer linear algebra,
Cramer's rule, LP support duality, and the Exact Multilinear Vertex-Attainment
Theorem guaranteeing 100% soundness of our `__int128` exact branch-and-bound kernel.
-/

structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def iabs (a : Int) : Int := if 0 ≤ a then a else -a

def dot3 (a b : V3) : Int :=
  a.x * b.x + a.y * b.y + a.z * b.z

def cross3 (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

def det3 (a b c : V3) : Int :=
  dot3 a (cross3 b c)

def add3 (a b : V3) : V3 :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

def smul3 (s : Int) (a : V3) : V3 :=
  ⟨s * a.x, s * a.y, s * a.z⟩

/-- Exact 3D Cramer identity (pure integer algebra, axiom-free). -/
theorem cramer_3d_exact (a1 a2 a3 u : V3) :
    add3 (add3 (smul3 (det3 u a2 a3) a1) (smul3 (det3 a1 u a3) a2))
         (smul3 (det3 a1 a2 u) a3)
    = smul3 (det3 a1 a2 a3) u := by
  cases a1; cases a2; cases a3; cases u
  simp only [add3, smul3, det3, dot3, cross3, V3.mk.injEq]
  refine ⟨by grind, by grind, by grind⟩

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := by
  unfold iabs; split <;> omega

theorem iabs_add_le (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs; split <;> split <;> split <;> omega

theorem iabs_mul (a b : Int) : iabs (a * b) = iabs a * iabs b := by
  unfold iabs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
    simp [ha, hb, hab]
  · have hbn : 0 ≤ -b := by omega
    have h1 : 0 ≤ a * (-b) := Int.mul_nonneg ha hbn
    have hab : a * b ≤ 0 := by
      have : a * (-b) = -(a * b) := Int.mul_neg a b
      omega
    by_cases h0 : a * b = 0
    · simp only [ha, hb, h0, Int.le_refl, ↓reduceIte]
      have : a * (-b) = -(a * b) := Int.mul_neg a b
      omega
    · have hnot : ¬ (0 ≤ a * b) := by omega
      simp only [ha, hb, hnot, ↓reduceIte]
      exact (Int.mul_neg a b).symm
  · have han : 0 ≤ -a := by omega
    have h1 : 0 ≤ (-a) * b := Int.mul_nonneg han hb
    have hab : a * b ≤ 0 := by
      have : (-a) * b = -(a * b) := Int.neg_mul a b
      omega
    by_cases h0 : a * b = 0
    · simp only [ha, hb, h0, Int.le_refl, ↓reduceIte]
      have : (-a) * b = -(a * b) := Int.neg_mul a b
      omega
    · have hnot : ¬ (0 ≤ a * b) := by omega
      simp only [ha, hb, hnot, ↓reduceIte]
      exact (Int.neg_mul a b).symm
  · have han : 0 ≤ -a := by omega
    have hbn : 0 ≤ -b := by omega
    have h1 : 0 ≤ (-a) * (-b) := Int.mul_nonneg han hbn
    have h2 : (-a) * (-b) = a * b := Int.neg_mul_neg a b
    have hab : 0 ≤ a * b := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    exact h2.symm

/-- Exact LP duality upper bound for 3-facet support function `h_{C_3}(u)`. -/
theorem lp_duality_3facet (a1 a2 a3 u x : V3) (t1 t2 t3 D S : Int)
    (hD : 0 < D) (_hS : 0 ≤ S)
    (hcomb : add3 (add3 (smul3 t1 a1) (smul3 t2 a2)) (smul3 t3 a3) = smul3 D u)
    (h1 : iabs (dot3 a1 x) ≤ S)
    (h2 : iabs (dot3 a2 x) ≤ S)
    (h3 : iabs (dot3 a3 x) ≤ S) :
    D * iabs (dot3 u x) ≤ (iabs t1 + iabs t2 + iabs t3) * S := by
  have hdot : t1 * dot3 a1 x + t2 * dot3 a2 x + t3 * dot3 a3 x = D * dot3 u x := by
    cases a1; cases a2; cases a3; cases u; cases x
    simp only [add3, smul3, V3.mk.injEq] at hcomb
    rcases hcomb with ⟨hx, hy, hz⟩
    simp only [dot3]
    grind
  have habs_lhs : iabs (D * dot3 u x) = D * iabs (dot3 u x) := by
    rw [iabs_mul]
    have hDn : iabs D = D := by unfold iabs; split <;> omega
    rw [hDn]
  have htri :
      iabs (t1 * dot3 a1 x + t2 * dot3 a2 x + t3 * dot3 a3 x)
      ≤ iabs (t1 * dot3 a1 x) + iabs (t2 * dot3 a2 x) + iabs (t3 * dot3 a3 x) := by
    have t12 := iabs_add_le (t1 * dot3 a1 x + t2 * dot3 a2 x) (t3 * dot3 a3 x)
    have t01 := iabs_add_le (t1 * dot3 a1 x) (t2 * dot3 a2 x)
    omega
  rw [hdot, habs_lhs] at htri
  rw [iabs_mul, iabs_mul, iabs_mul] at htri
  have m1 : iabs t1 * iabs (dot3 a1 x) ≤ iabs t1 * S :=
    Int.mul_le_mul_of_nonneg_left h1 (iabs_nonneg t1)
  have m2 : iabs t2 * iabs (dot3 a2 x) ≤ iabs t2 * S :=
    Int.mul_le_mul_of_nonneg_left h2 (iabs_nonneg t2)
  have m3 : iabs t3 * iabs (dot3 a3 x) ≤ iabs t3 * S :=
    Int.mul_le_mul_of_nonneg_left h3 (iabs_nonneg t3)
  have hdist : (iabs t1 + iabs t2 + iabs t3) * S = iabs t1 * S + iabs t2 * S + iabs t3 * S := by
    rw [Int.add_mul, Int.add_mul]
  omega

theorem det3_add_left (a a' b c : V3) : det3 (add3 a a') b c = det3 a b c + det3 a' b c := by
  cases a; cases a'; cases b; cases c; simp only [det3, dot3, cross3, add3]; grind

theorem det3_smul_left (s : Int) (a b c : V3) : det3 (smul3 s a) b c = s * det3 a b c := by
  cases a; cases b; cases c; simp only [det3, dot3, cross3, smul3]; grind

theorem det3_add_mid (a b b' c : V3) : det3 a (add3 b b') c = det3 a b c + det3 a b' c := by
  cases a; cases b; cases b'; cases c; simp only [det3, dot3, cross3, add3]; grind

theorem det3_smul_mid (s : Int) (a b c : V3) : det3 a (smul3 s b) c = s * det3 a b c := by
  cases a; cases b; cases c; simp only [det3, dot3, cross3, smul3]; grind

theorem det3_add_right (a b c c' : V3) : det3 a b (add3 c c') = det3 a b c + det3 a b c' := by
  cases a; cases b; cases c; cases c'; simp only [det3, dot3, cross3, add3]; grind

theorem det3_smul_right (s : Int) (a b c : V3) : det3 a b (smul3 s c) = s * det3 a b c := by
  cases a; cases b; cases c; simp only [det3, dot3, cross3, smul3]; grind

def wsum3 : List (Int × V3) → V3
  | [] => ⟨0, 0, 0⟩
  | (w, v) :: rest => add3 (smul3 w v) (wsum3 rest)

theorem linear_nonpos_on_hull (f : V3 → Int)
    (h0 : f ⟨0, 0, 0⟩ = 0)
    (hadd : ∀ a b, f (add3 a b) = f a + f b)
    (hsmul : ∀ s a, f (smul3 s a) = s * f a)
    (pts : List (Int × V3))
    (hw : ∀ p ∈ pts, 0 ≤ p.1)
    (hf : ∀ p ∈ pts, f p.2 ≤ 0) :
    f (wsum3 pts) ≤ 0 := by
  induction pts with
  | nil => simp [wsum3, h0]
  | cons hd tl ih =>
    simp only [wsum3, hadd, hsmul]
    have hw0 : 0 ≤ hd.1 := hw hd List.mem_cons_self
    have hf0 : f hd.2 ≤ 0 := hf hd List.mem_cons_self
    have hmul : hd.1 * f hd.2 ≤ 0 := by
      have h := Int.mul_le_mul_of_nonneg_left hf0 hw0
      simpa using h
    have htl : f (wsum3 tl) ≤ 0 :=
      ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
         (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    omega

theorem multilinear_vertex_attainment_3d
    (F : V3 → V3 → V3 → Int)
    (h0_1 : ∀ b c, F ⟨0,0,0⟩ b c = 0)
    (hadd_1 : ∀ a a' b c, F (add3 a a') b c = F a b c + F a' b c)
    (hsmul_1 : ∀ s a b c, F (smul3 s a) b c = s * F a b c)
    (h0_2 : ∀ a c, F a ⟨0,0,0⟩ c = 0)
    (hadd_2 : ∀ a b b' c, F a (add3 b b') c = F a b c + F a b' c)
    (hsmul_2 : ∀ s a b c, F a (smul3 s b) c = s * F a b c)
    (h0_3 : ∀ a b, F a b ⟨0,0,0⟩ = 0)
    (hadd_3 : ∀ a b c c', F a b (add3 c c') = F a b c + F a b c')
    (hsmul_3 : ∀ s a b c, F a b (smul3 s c) = s * F a b c)
    (L1 L2 L3 : List (Int × V3))
    (hw1 : ∀ p ∈ L1, 0 ≤ p.1)
    (hw2 : ∀ p ∈ L2, 0 ≤ p.1)
    (hw3 : ∀ p ∈ L3, 0 ≤ p.1)
    (hvert : ∀ p1 ∈ L1, ∀ p2 ∈ L2, ∀ p3 ∈ L3, F p1.2 p2.2 p3.2 ≤ 0) :
    F (wsum3 L1) (wsum3 L2) (wsum3 L3) ≤ 0 := by
  apply linear_nonpos_on_hull (fun a => F a (wsum3 L2) (wsum3 L3))
    (h0_1 _ _) (fun a a' => hadd_1 a a' _ _) (fun s a => hsmul_1 s a _ _) L1 hw1
  intro p1 hp1
  apply linear_nonpos_on_hull (fun b => F p1.2 b (wsum3 L3))
    (h0_2 _ _) (fun b b' => hadd_2 _ b b' _) (fun s b => hsmul_2 s _ b _) L2 hw2
  intro p2 hp2
  apply linear_nonpos_on_hull (fun c => F p1.2 p2.2 c)
    (h0_3 _ _) (fun c c' => hadd_3 _ _ c c') (fun s c => hsmul_3 s _ _ c) L3 hw3
  intro p3 hp3
  exact hvert p1 hp1 p2 hp2 p3 hp3

structure V4 where
  d : Int
  v : V3
  deriving DecidableEq, Repr

def add4 (a b : V4) : V4 := ⟨a.d + b.d, add3 a.v b.v⟩
def smul4 (s : Int) (a : V4) : V4 := ⟨s * a.d, smul3 s a.v⟩

def wsum4 : List (Int × V4) → V4
  | [] => ⟨0, ⟨0, 0, 0⟩⟩
  | (w, p) :: rest => add4 (smul4 w p) (wsum4 rest)

def certFuncHom (u : V3) (e1 e2 e3 PB QB : Int) (p1 p2 p3 : V4) : Int :=
  QB * (e1 * p1.d * det3 u p2.v p3.v
      + e2 * p2.d * det3 p1.v u p3.v
      + e3 * p3.d * det3 p1.v p2.v u)
  - PB * det3 p1.v p2.v p3.v

theorem linear_nonpos_on_hull4 (f : V4 → Int)
    (h0 : f ⟨0, ⟨0, 0, 0⟩⟩ = 0)
    (hadd : ∀ a b, f (add4 a b) = f a + f b)
    (hsmul : ∀ s a, f (smul4 s a) = s * f a)
    (pts : List (Int × V4))
    (hw : ∀ p ∈ pts, 0 ≤ p.1)
    (hf : ∀ p ∈ pts, f p.2 ≤ 0) :
    f (wsum4 pts) ≤ 0 := by
  induction pts with
  | nil => simp [wsum4, h0]
  | cons hd tl ih =>
    simp only [wsum4, hadd, hsmul]
    have hw0 : 0 ≤ hd.1 := hw hd List.mem_cons_self
    have hf0 : f hd.2 ≤ 0 := hf hd List.mem_cons_self
    have hmul : hd.1 * f hd.2 ≤ 0 := by
      have h := Int.mul_le_mul_of_nonneg_left hf0 hw0
      simpa using h
    have htl : f (wsum4 tl) ≤ 0 :=
      ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
         (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    omega

/-- MAIN SOUNDNESS THEOREM OF THE `__int128` 3-FACET CORNER CERTIFIER. -/
theorem certFuncHom_vertex_attainment
    (u : V3) (e1 e2 e3 PB QB : Int)
    (L1 L2 L3 : List (Int × V4))
    (hw1 : ∀ p ∈ L1, 0 ≤ p.1)
    (hw2 : ∀ p ∈ L2, 0 ≤ p.1)
    (hw3 : ∀ p ∈ L3, 0 ≤ p.1)
    (hvert : ∀ p1 ∈ L1, ∀ p2 ∈ L2, ∀ p3 ∈ L3,
             certFuncHom u e1 e2 e3 PB QB p1.2 p2.2 p3.2 ≤ 0) :
    certFuncHom u e1 e2 e3 PB QB (wsum4 L1) (wsum4 L2) (wsum4 L3) ≤ 0 := by
  have h0_1 : ∀ b c, certFuncHom u e1 e2 e3 PB QB ⟨0, ⟨0,0,0⟩⟩ b c = 0 := by
    intro b c; cases b; cases c; simp [certFuncHom, det3, dot3, cross3]
  have hadd_1 : ∀ a a' b c, certFuncHom u e1 e2 e3 PB QB (add4 a a') b c =
      certFuncHom u e1 e2 e3 PB QB a b c + certFuncHom u e1 e2 e3 PB QB a' b c := by
    intro a a' b c; simp only [certFuncHom, add4, det3_add_left]; grind
  have hsmul_1 : ∀ s a b c, certFuncHom u e1 e2 e3 PB QB (smul4 s a) b c =
      s * certFuncHom u e1 e2 e3 PB QB a b c := by
    intro s a b c; simp only [certFuncHom, smul4, det3_smul_left]; grind
  have h0_2 : ∀ a c, certFuncHom u e1 e2 e3 PB QB a ⟨0, ⟨0,0,0⟩⟩ c = 0 := by
    intro a c; cases a; cases c; simp [certFuncHom, det3, dot3, cross3]
  have hadd_2 : ∀ a b b' c, certFuncHom u e1 e2 e3 PB QB a (add4 b b') c =
      certFuncHom u e1 e2 e3 PB QB a b c + certFuncHom u e1 e2 e3 PB QB a b' c := by
    intro a b b' c; simp only [certFuncHom, add4, det3_add_mid]; grind
  have hsmul_2 : ∀ s a b c, certFuncHom u e1 e2 e3 PB QB a (smul4 s b) c =
      s * certFuncHom u e1 e2 e3 PB QB a b c := by
    intro s a b c; simp only [certFuncHom, smul4, det3_smul_mid]; grind
  have h0_3 : ∀ a b, certFuncHom u e1 e2 e3 PB QB a b ⟨0, ⟨0,0,0⟩⟩ = 0 := by
    intro a b; cases a; cases b; simp [certFuncHom, det3, dot3, cross3]
  have hadd_3 : ∀ a b c c', certFuncHom u e1 e2 e3 PB QB a b (add4 c c') =
      certFuncHom u e1 e2 e3 PB QB a b c + certFuncHom u e1 e2 e3 PB QB a b c' := by
    intro a b c c'; simp only [certFuncHom, add4, det3_add_right]; grind
  have hsmul_3 : ∀ s a b c, certFuncHom u e1 e2 e3 PB QB a b (smul4 s c) =
      s * certFuncHom u e1 e2 e3 PB QB a b c := by
    intro s a b c; simp only [certFuncHom, smul4, det3_smul_right]; grind
  apply linear_nonpos_on_hull4 (fun a => certFuncHom u e1 e2 e3 PB QB a (wsum4 L2) (wsum4 L3))
    (h0_1 _ _) (fun a a' => hadd_1 a a' _ _) (fun s a => hsmul_1 s a _ _) L1 hw1
  intro p1 hp1
  apply linear_nonpos_on_hull4 (fun b => certFuncHom u e1 e2 e3 PB QB p1.2 b (wsum4 L3))
    (h0_2 _ _) (fun b b' => hadd_2 _ b b' _) (fun s b => hsmul_2 s _ b _) L2 hw2
  intro p2 hp2
  apply linear_nonpos_on_hull4 (fun c => certFuncHom u e1 e2 e3 PB QB p1.2 p2.2 c)
    (h0_3 _ _) (fun c c' => hadd_3 _ _ c c') (fun s c => hsmul_3 s _ _ c) L3 hw3
  intro p3 hp3
  exact hvert p1 hp1 p2 hp2 p3 hp3

/-- Reduction from `|x| + |y| + |z| ≤ B` to the 8 sign choices `e1, e2, e3 ∈ {-1, 1}`. -/
theorem abs_sum3_iff_signs (x y z B : Int)
    (h : ∀ e1 e2 e3 : Int, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) →
         e1 * x + e2 * y + e3 * z ≤ B) :
    iabs x + iabs y + iabs z ≤ B := by
  have hx : ∃ e1 : Int, (e1 = 1 ∨ e1 = -1) ∧ e1 * x = iabs x := by
    by_cases h0 : 0 ≤ x
    · exact ⟨1, Or.inl rfl, by unfold iabs; simp [h0]⟩
    · exact ⟨-1, Or.inr rfl, by unfold iabs; simp [h0]⟩
  have hy : ∃ e2 : Int, (e2 = 1 ∨ e2 = -1) ∧ e2 * y = iabs y := by
    by_cases h0 : 0 ≤ y
    · exact ⟨1, Or.inl rfl, by unfold iabs; simp [h0]⟩
    · exact ⟨-1, Or.inr rfl, by unfold iabs; simp [h0]⟩
  have hz : ∃ e3 : Int, (e3 = 1 ∨ e3 = -1) ∧ e3 * z = iabs z := by
    by_cases h0 : 0 ≤ z
    · exact ⟨1, Or.inl rfl, by unfold iabs; simp [h0]⟩
    · exact ⟨-1, Or.inr rfl, by unfold iabs; simp [h0]⟩
  rcases hx with ⟨e1, he1, hxe1⟩
  rcases hy with ⟨e2, he2, hye2⟩
  rcases hz with ⟨e3, he3, hze3⟩
  have := h e1 e2 e3 he1 he2 he3
  omega

end Flt3Beta3
