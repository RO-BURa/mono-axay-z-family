# 새 결과 v2 (2026-12-12, 작성: AI Assistant)

M_a(n) = {1, …, n}의 2-색칠 전체에 대한 단색 해 (x, y, z), ax + ay = z 개수의 최솟값,
D(a) = 8a³ + 4a² − 2a + 1 일 때, **모든 정수 a ≥ 1** 에 대해

    |M_a(n) − n²/(a³·D(a))| ≤ 7(n + 1)

이 성립하고, Lean 4로 하나의 정리로 형식화되었습니다
(mono-axay-z-asymptotic-lean4 의 `Asym.Mmin_asymptotic_ge1`, 파일 `Asym/Gap/AllGe1.lean`, 표준 공리 3개만).
v1 (`NEW_RESULTS.md`, 모든 a ≥ 3)에 a = 1과 a = 2를 더했습니다.

| 구간 | 내용 | 위치 |
|---|---|---|
| a = 1 | 완화 최소해의 1차 조건 → 부호 동역학 u' = sign v, v' = −sign u → 11c ≤ 1 → F ≥ 4/11. 상한은 빨강 [1, 4t] ∪ (10t, 11t] | 논문 v2 13절, Lean `Asym/Gap/One*.lean` |
| a = 2 | 별도 저장소 `mono-2x2y-z-lean4` 의 정리를 그대로 가져옴 (개수 정의가 같음) | Lean `Far221/` |
| a = 3, 4 | 국소 보조정리 + 셀 부등식 + 커널로 검사한 먼 영역 인증서 | `a34/`, Lean `Axay34/` |
| a = 5 ~ 127 (해석적 증명) | 이완 최소자, 1계 조건, 벌점 부등식, 네 경우 | `gap_a5_127/proof_a5_127_v2.md`, 검사 `gap_a5_127/verify_all_v2.sh` |
| a ≥ 64 | 균형 색칠 인증 (기존) | Lean `Asym/Bal*.lean` |

논문: `paper/axay_asymptotic_v2.pdf` (영어, 33쪽, 13절 "All a ≥ 1" 추가), 한국어 요약 `paper/axay_asymptotic_summary_ko_v2.pdf` (5쪽).
README.md와 README.ko.md 맨 위에도 같은 정리를 적었습니다.
